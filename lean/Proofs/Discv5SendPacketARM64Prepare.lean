import Proofs.Discv5SendPacketARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance load_gpr add_gpr)
open Discv5.Bucket.ARM64 (Access pushed setupTrace offset_in savedBytes saved_length)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option linter.unusedSimpArgs false

def plain (s : State) (i : Nat) : Access := ⟨sitePC s.pc i, none, none⟩

theorem write_site {actual : Nat} {initial s : State} (entry : Entry actual initial) (i : Site)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running) (pc : s.pc = sitePC initial.pc i)
    (r : BitVec 5) (v : Address)
    (step : (program initial.pc).evalInst instructions[i.val]! s = writeAt s r v (s.pc + 4#64))
    (event : observe s instructions[i.val]! = ⟨s.pc, none, none⟩) :
    Replay initial.pc (continuation initial) s [plain initial i]
      (writeAt s r v (sitePC initial.pc (i.val + 1))) := by
  have next := retire_body entry i loaded live pc step
  rw [event, pc, site_advance] at next
  exact next

theorem packet_length_mask (n : Nat) (fit : n ≤ 1280) :
    ((BitVec.ofNat 64 n + 63#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (length n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have small : n < 2 ^ 64 := by omega
  have sumSmall : n + 63 < 2 ^ 64 := by omega
  have lengthSmall : length n < 2 ^ 64 := by unfold length dataOffset; omega
  change ((n % 2^64 + 63) % 2^64 &&& 18446744073709551608) = length n % 2^64
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sumSmall, Nat.mod_eq_of_lt lengthSmall]
  let m := n + 63
  have upper : (m &&& 18446744073709551608) / 8 = m / 8 := by
    change (m &&& 18446744073709551608) / 2^3 = m / 8
    rw [Nat.and_div_two_pow]
    have mask : 18446744073709551608 / 2^3 = 2^61 - 1 := by decide
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by dsimp [m]; omega)]
  have lower : (m &&& 18446744073709551608) % 8 = 0 := by
    change (m &&& 18446744073709551608) % 2^3 = 0
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    change m &&& 0 = 0
    exact Nat.and_zero _
  change (m &&& 18446744073709551608) = length n
  have split := Nat.mod_add_div (m &&& 18446744073709551608) 8
  unfold length dataOffset
  omega

theorem packet_length_bounds (n : Nat) : 56 + n ≤ length n ∧ length n ≤ 63 + n ∧ length n % 8 = 0 := by
  unfold length dataOffset
  omega

theorem byteList_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (byteList s).toNat = (scratch s).toNat + 6776 := by
  have fit := entry.scratchExtent
  unfold byteList
  exact BitVec.toNat_add_of_lt (by change (scratch s).toNat + 6776 < 2^64; omega)

theorem length_field_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (lengthField s).toNat = (scratch s).toNat + 6792 := by
  unfold lengthField
  have fit := entry.scratchExtent
  rw [BitVec.toNat_add, byteList_nat entry, show (16#64).toNat = 16 by rfl, Nat.mod_eq_of_lt (by omega)]

theorem header_valid {actual : Nat} {s : State} (entry : Entry actual s) : (headerLoan s).Valid := by
  change (lengthField s).toNat + 8 ≤ 2^64
  rw [length_field_nat entry]
  have fit := entry.scratchExtent
  omega

theorem input_valid {actual : Nat} {s : State} (entry : Entry actual s) : (input s).Valid := by
  change (byteList s + 24#64).toNat + packetLength s ≤ 2^64
  have bound := entry.scratchExtent
  have limit := entry.lengthLimit
  rw [BitVec.toNat_add, byteList_nat entry]
  change ((scratch s).toNat + 6776 + 24) % 2^64 + packetLength s ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def stateSaved (s : State) : State := writeAt (pushed s 6) 28 (scratch s) (sitePC s.pc 8)
def endpointSaved (s : State) : State := writeAt (stateSaved s) 19 (s.readReg64 .x1) (sitePC s.pc 9)
def offsetLoaded (s : State) : State := writeAt (endpointSaved s) 20 6776 (sitePC s.pc 10)
def pointerLoaded (s : State) : State := writeAt (offsetLoaded s) 20 (byteList s) (sitePC s.pc 11)
def lengthLoaded (s : State) : State := writeAt (pointerLoaded s) 21 (s.mem.read64 (lengthField s)) (sitePC s.pc 12)
def adjustLength (s : State) : State := writeAt (lengthLoaded s) 2
  (s.mem.read64 (lengthField s) + 63#64) (sitePC s.pc 13)
def alignedLength (s : State) : State := writeAt (adjustLength s) 2
  (BitVec.ofNat 64 (length (packetLength s))) (sitePC s.pc 14)
def beforeAction (s : State) : State := writeAt (alignedLength s) 1 kind (sitePC s.pc 15)
def actionEntryState (s : State) : State := writeAt (beforeAction s) 30 (actionResume s.pc) (actionPC s.pc)

def enterTrace (s : State) : List Access :=
  setupTrace s ++ [plain s 7, plain s 8, plain s 9, plain s 10, ⟨sitePC s.pc 11, some (lengthField s, 8), none⟩,
    plain s 12, plain s 13, plain s 14, plain s 15]

theorem length_in_header {actual : Nat} {s : State} (entry : Entry actual s) (j : Nat) (fits : j < 8) :
    (headerLoan s).Contains (lengthField s + BitVec.ofNat 64 j) := offset_in (header_valid entry) fits

theorem entryMemory_preserves {actual : Nat} {s : State} (entry : Entry actual s) {r : Region}
    (known : r ∈ readRegions s) {a : Address} (inside : r.Contains a) :
    (actionEntryState s).mem.cells a = s.mem.cells a := by
  have safe : ¬(stack s).Contains a := (entry.stacksApart r (.tail _ known)).1 a inside
  have size : (savedBytes s 6).length ≤ 96 := by
    rw [saved_length]
    decide
  have unchanged := stack_prefix_outside (s := s) entry size safe
  simpa only [actionEntryState, beforeAction, alignedLength, adjustLength, lengthLoaded, pointerLoaded,
    offsetLoaded, endpointSaved, stateSaved, writeAt, pushed, State.writeReg64, State.setPC, State.setMem, stack, Discv5.Bucket.ARM64.stack] using unchanged

theorem prepare {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (enterTrace s) (actionEntryState s) := by
  have image : ImageLoaded s.pc (pushed s 6).mem := by
    simp only [pushed, State.setMem, State.writeReg64, State.setPC]
    change ImageLoaded s.pc (s.mem.writeBytes (stack s).base (savedBytes s 6))
    exact caller_image_after_pushes (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have h7 := write_site (s := pushed s 6) entry 7 image entry.running rfl 28 (scratch s)
    (eval_move (pushed s 6) 28 0 (by decide)) rfl
  have h8 := write_site (s := stateSaved s) entry 8 image entry.running rfl 19 (s.readReg64 .x1)
    (eval_move _ 19 1 (by decide)) rfl
  have h9 := write_site (s := endpointSaved s) entry 9 image entry.running rfl 20 6776
    (eval_constant _ 20 6776 (by decide)) rfl
  have h10 := write_site (s := offsetLoaded s) entry 10 image entry.running rfl 20 (byteList s)
    (add_gpr s.pc (offsetLoaded s) (.gpr 20) (.gpr 28) (.gpr 20)) rfl
  have bytes (j : Nat) (fits : j < 8) :
      (pointerLoaded s).mem.cells (lengthField s + BitVec.ofNat 64 j) =
        s.mem.cells (lengthField s + BitVec.ofNat 64 j) :=
    entryMemory_preserves entry (r := headerLoan s) (by simp [readRegions])
      (length_in_header entry j fits)
  have address : (pointerLoaded s).readReg64 (.gpr 20) + 16 = lengthField s := rfl
  have readable : (pointerLoaded s).mem.canRead (lengthField s) 8 = true :=
    (canRead_same _ _ bytes).trans entry.lengthRead
  have result : (program s.pc).evalInst instructions[11]! (pointerLoaded s) = lengthLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 20) 16)) (pointerLoaded s) = _
    rw [load_gpr _ _ _ _ _ (address.symm ▸ readable), address, read64_same _ bytes]
    unfold lengthLoaded
    have edge := site_advance s.pc 11
    change writeAt (pointerLoaded s) 21 (s.mem.read64 (lengthField s)) (sitePC s.pc 11 + 4#64) = _
    rw [edge]
  have h11 := retire_body (current := pointerLoaded s) entry 11 image entry.running rfl result
  have h12 := write_site (s := lengthLoaded s) entry 12 image entry.running rfl 2
    (s.mem.read64 (lengthField s) + 63#64) (eval_add _ 2 21 63 (by decide)) rfl
  have masking : (program s.pc).evalInst instructions[13]! (adjustLength s) =
      writeAt (adjustLength s) 2 (BitVec.ofNat 64 (length (packetLength s))) ((adjustLength s).pc + 4#64) := by
    have h := packet_length_mask (packetLength s) entry.lengthLimit
    rw [show BitVec.ofNat 64 (packetLength s) = s.mem.read64 (lengthField s) by
      unfold packetLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h
    change (writeAt (adjustLength s) 2 ((s.mem.read64 (lengthField s) + 63#64) &&& 0xfffffffffffffff8#64)
      ((adjustLength s).pc + 4#64)) = _
    rw [h]
  have h13 := write_site (s := adjustLength s) entry 13 image entry.running rfl 2 _ masking rfl
  have h14 := write_site (s := alignedLength s) entry 14 image entry.running rfl 1 kind
    (eval_constant _ 1 1 (by decide)) rfl
  have branch : (program s.pc).evalInst instructions[15]! (beforeAction s) = actionEntryState s := by
    change writeAt (beforeAction s) 30 (sitePC s.pc 15 + 4#64) (sitePC s.pc 15 + (-204#64)) = _
    rw [site_advance, action_target]
    rfl
  have h15 := retire_body (current := beforeAction s) entry 15 image entry.running rfl branch
  have early := ((setup entry).append h7).append (h8.append (h9.append h10))
  exact early.append (h11.append (h12.append (h13.append (h14.append h15))))

end Discv5.SendPacket.ARM64
