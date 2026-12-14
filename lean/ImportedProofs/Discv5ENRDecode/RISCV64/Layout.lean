import ImportedProofs.Discv5ENRDecode.RISCV64.ZeroRun
import Proofs.ARM64.ImportedEntryInterference

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset
  caller_outside_delta read8_of_cell)

def inputBuffer (s : CPU) (input : ByteList) : Region := ⟨s.reg 10, input.size⟩
def scratchBuffer (s : CPU) (size : Nat) : Region := ⟨s.reg 11, size⟩
def outputBuffer (s : CPU) : Region := ⟨s.reg 12, 3208⟩
def stackBuffer (s : CPU) : Region := stackRegion (s.reg 2) 2064
def savedBuffer (s : CPU) : Region := regionSlice (stackBuffer s) 1936 104
def imageRegion (linked : LinkedImage) : Region := ⟨linkedAddress linked, fetchExtent⟩
def zeroCode (linked : LinkedImage) : Region := ⟨zeroAddress linked, 16⟩

structure Readable (m : Memory) (r : Region) : Prop where
  valid : r.Valid
  reads : ∀ a, r.Contains a → m.canRead a 1 = true

structure Writable (m : Memory) (r : Region) : Prop extends Readable m r where
  writes : ∀ a, r.Contains a → m.canWrite a 1 = true

structure Buffers (s : CPU) (input : ByteList) (size : Nat) : Prop where
  inputLayout : input.WellFormed
  record : Readable s.mem (inputBuffer s input)
  bytes : EncodedByteList s.mem (s.reg 10) input
  scratch : Writable s.mem (scratchBuffer s size)
  header : 8 ≤ size
  encodedSize : capacity s = BitVec.ofNat 64 size
  sizeFits : size < 2^64
  output : Writable s.mem (outputBuffer s)
  stack : Writable s.mem (stackBuffer s)
  available : 2064 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  arguments : ∀ r ∈ ([10,11,12] : List Reg), (s.reg r).toNat % 8 = 0
  even : (s.reg 1).toNat % 2 = 0
  inputScratch : (inputBuffer s input).Disjoint (scratchBuffer s size)
  inputOutput : (inputBuffer s input).Disjoint (outputBuffer s)
  inputStack : (inputBuffer s input).Disjoint (stackBuffer s)
  scratchOutput : (scratchBuffer s size).Disjoint (outputBuffer s)
  scratchStack : (scratchBuffer s size).Disjoint (stackBuffer s)
  outputStack : (outputBuffer s).Disjoint (stackBuffer s)

variable {linked : LinkedImage} {s : CPU} {input : ByteList} {size : Nat}

theorem Buffers.threshold (b : Buffers s input size) :
    capacity s < 10240#64 ↔ size < 10240 := by
  rw [b.encodedSize, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.sizeFits]
  rfl

theorem saved_base (s : CPU) : (savedBuffer s).base = frameBase s := by
  simp [savedBuffer, stackBuffer, stackRegion, regionSlice, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Buffers.frame_aligned (b : Buffers s input size) : (frameBase s).toNat % 16 = 0 := by
  have enough := b.available
  have aligned := b.aligned
  unfold frameBase
  rw [BitVec.toNat_sub_of_le (show (128#64).toNat ≤ (s.reg 2).toNat from Nat.le_trans (by decide) enough)]
  change ((s.reg 2).toNat - 128) % 16 = 0
  omega

theorem Buffers.saved_valid (b : Buffers s input size) : (savedBuffer s).Valid :=
  regionSlice_valid _ _ _ b.stack.valid (by change 1936 + 104 ≤ 2064; decide)

theorem Buffers.saved_stack (b : Buffers s input size) :
    ∀ p, (savedBuffer s).Contains p → (stackBuffer s).Contains p :=
  regionSlice_inside _ _ _ b.stack.valid (by change 1936 + 104 ≤ 2064; decide)

theorem Buffers.saved_outside (b : Buffers s input size) {a : Addr} (apart : ¬(stackBuffer s).Contains a) :
    (saveMemory s).cells a = s.mem.cells a := by
  have outside := caller_outside_delta _ b.saved_valid a fun inside => apart (b.saved_stack _ inside)
  rw [saved_base] at outside
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 13 _ outside


theorem Buffers.slot_aligned (b : Buffers s input size) (i : Nat) :
    (frameBase s + slot i).toNat % 8 = 0 := by
  have h := b.frame_aligned
  rw [BitVec.toNat_add, slot, BitVec.toNat_ofNat]
  omega

theorem Buffers.access (b : Buffers s input size) (pc : s.pc = linkedAddress linked)
    (resident : Resident linked s) : GuardAccess linked s := by
  refine ⟨pc, resident, ?_, ?_, ?_, ?_, b.even⟩
  · intro i fit
    have w := caller_region_write _ _ b.saved_valid
      (fun a hit => b.stack.writes a (b.saved_stack _ hit)) (8 * i) 8 (by change 8 * i + 8 ≤ 104; omega)
    rw [saved_base] at w
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨b.slot_aligned i, w⟩
  · intro i fit
    have r := caller_region_read _ _ b.saved_valid
      (fun a hit => b.stack.reads a (b.saved_stack _ hit)) (8 * i) 8 (by change 8 * i + 8 ≤ 104; omega)
    rw [saved_base] at r
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨b.slot_aligned i, r⟩
  · have r := caller_region_read _ _ b.scratch.valid b.scratch.reads 0 8 b.header
    rw [BitVec.add_zero] at r
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨b.arguments _ (by simp), r⟩
  · intro i
    have inside := caller_region_contains_offset _ b.scratch.valid i.val
      (Nat.lt_of_lt_of_le i.isLt b.header)
    have outside := caller_outside_delta _ b.saved_valid _
      (fun live => b.scratchStack _ ⟨inside, b.saved_stack _ live⟩)
    rw [saved_base] at outside
    exact outside

end Discv5.ENRDecode.RISCV64
