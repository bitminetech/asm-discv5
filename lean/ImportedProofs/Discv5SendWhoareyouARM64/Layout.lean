import ImportedProofs.Discv5SendWhoareyouARM64.Wire
import ImportedProofs.Discv5SendWhoareyouARM64.Restore

namespace Discv5.SendWhoareyou.ARM64

set_option maxRecDepth 8192


open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write caller_region_read)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_canRead writeWords_outside)
open Discv5.Copy.ARM64 (Within readBytes)

def stack (s : State) : Region := stackRegion s.sp 1520

def scratch (s : State) : Region := ⟨s.readReg64 .x0, 65536⟩

def slot (s : State) : Region := ⟨s.readReg64 .x1, 136⟩

structure StackLoan (s : State) : Prop where
  available : 1520 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  read : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true

structure ScratchLoan (s : State) : Prop where
  valid : (scratch s).Valid
  read : ∀ p, (scratch s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (scratch s).Contains p → s.mem.canWrite p 1 = true

structure ChallengeLoan (s : State) (challenge : Challenge) : Prop where
  valid : (slot s).Valid
  read : ∀ p, (slot s).Contains p → s.mem.canRead p 1 = true
  key : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (EthLibPacket.Networking.Discv5.maskingKey challenge.peer)[i].toBitVec
  destination : challenge.destination.wellFormed
  endpoint : ∀ i : Fin 32, s.mem.read8 ((s.readReg64 .x1 + 32#64) + BitVec.ofNat 64 i.val) =
    Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i
  iv : ∀ i : Fin 16, s.mem.read8 ((s.readReg64 .x1 + 72#64) + BitVec.ofNat 64 i.val) = challenge.iv[i].toBitVec
  header : readBytes s.mem (s.readReg64 .x1 + 88#64) 47 = challenge.headerBytes.map UInt8.toBitVec

private theorem aligned_low (ptr : Address) (h : ptr.toNat % 16 = 0) : ptr &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change ptr.toNat &&& 15 = 0
  rw [show 15 = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem frame_aligned (s : State) (loan : StackLoan s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 := by
  apply aligned_low
  have enough := loan.available
  have natural : (s.sp - 96#64).toNat = s.sp.toNat - 96 := by
    have small := s.sp.isLt
    rw [BitVec.toNat_sub]
    change (2^64 - 96 + s.sp.toNat) % 2^64 = _
    have expand : 2^64 - 96 + s.sp.toNat = (s.sp.toNat - 96) + 2^64 := by omega
    rw [expand, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [natural]
  have := loan.aligned
  omega

private theorem frame_slice (s : State) :
    Crypto.HMACSHA256.regionSlice (stack s) 1424 96 = stackRegion s.sp 96 :=
  stackRegion_slice s.sp 1520 1424 96 (by decide)

private theorem frame_subset (s : State) (loan : StackLoan s) (p : Address)
    (held : (stackRegion s.sp 96).Contains p) : (stack s).Contains p := by
  rw [← frame_slice s] at held
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ loan.available)
    (by change 1424 + 96 ≤ 1520; decide) p held

theorem frame_inside (s : State) (loan : StackLoan s) (p : Address) (held : Within (s.sp - 96#64) 96 p) :
    (stack s).Contains p := by
  obtain ⟨offset, fits, loc⟩ := held
  have frame : (stackRegion s.sp 96).Valid := stackRegion_valid _ _ (by have := loan.available; omega)
  apply frame_subset s loan p
  change p = (stackRegion s.sp 96).base + BitVec.ofNat 64 offset at loc
  rw [loc]
  exact caller_region_contains_offset (stackRegion s.sp 96) frame offset fits

theorem save_grants (s : State) (loan : StackLoan s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have valid : (stackRegion s.sp 96).Valid := stackRegion_valid _ _ (by have := loan.available; omega)
  apply caller_region_write s.mem (stackRegion s.sp 96) valid
  · intro p held
    apply loan.write p
    rw [← frame_slice s] at held
    exact regionSlice_inside _ _ _ (stackRegion_valid _ _ loan.available)
      (by change 1424 + 96 ≤ 1520; decide) _ held
  · have := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega

theorem scratch_reads (s : State) (loan : ScratchLoan s) (off n : Nat) (bound : off + n ≤ 65536) :
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) n = true :=
  caller_region_read _ _ loan.valid loan.read off n bound

theorem scratch_writes (s : State) (loan : ScratchLoan s) (off n : Nat) (bound : off + n ≤ 65536) :
    s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 off) n = true :=
  caller_region_write _ _ loan.valid loan.write off n bound

theorem prepare_header_of_loans (s : State) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s) :
    Crypto.ARM64.Imported.runDecoded Fragment.prepareHeader.operations s = headerPrepared s := by
  apply prepare_header s (by exact beq_iff_eq.mpr (aligned_low _ stackLoan.aligned)) (frame_aligned s stackLoan)
    (save_grants s stackLoan)
  · intro j
    simpa only [maskInput, BitVec.add_assoc, ← BitVec.ofNat_add] using
      scratch_writes s scratchLoan (11016 + 8 * j.val) 8 (by have := j.isLt; omega)
  · intro j
    simpa only [maskInput, maskOutput, BitVec.add_assoc, ← BitVec.ofNat_add] using
      scratch_writes s scratchLoan (11016 + 80 + 8 * j.val) 8 (by have := j.isLt; omega)

theorem prepare_iv_of_loan (s : State)
    (valid : (⟨s.readReg64 .x28, 65536⟩ : Region).Valid)
    (write : ∀ p, (⟨s.readReg64 .x28, 65536⟩ : Region).Contains p → s.mem.canWrite p 1 = true) :
    Crypto.ARM64.Imported.runDecoded Fragment.prepareIV.operations s = ivPrepared s := by
  apply prepare_iv
  intro j
  simpa only [packetList, BitVec.add_assoc, ← BitVec.ofNat_add] using
    caller_region_write s.mem ⟨s.readReg64 .x28, 65536⟩ valid write (6776 + 8 * j.val) 8
      (by have := j.isLt; change 6776 + 8 * j.val + 8 ≤ 65536; omega)

theorem saved_words (s : State) (i : Fin 12) :
    (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) :=
  writeWords_word _ _ _ 12 _ i.isLt (by decide)

end Discv5.SendWhoareyou.ARM64
