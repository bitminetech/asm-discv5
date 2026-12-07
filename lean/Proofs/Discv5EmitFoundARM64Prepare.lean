import Proofs.Discv5EmitFoundARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.EmitFound.ARM64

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

theorem record_length_mask (n : Nat) (fit : n ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE) :
    ((BitVec.ofNat 64 n + 63#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (length n) := by
  have finite : ∀ x : Fin 301,
      ((BitVec.ofNat 64 x.val + 63#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (length x.val) := by
    decide +kernel
  exact finite ⟨n, Nat.lt_succ_of_le fit⟩

theorem byteList_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (byteList s).toNat = (scratch s).toNat + 10688 := by
  have fit := entry.scratchExtent
  unfold byteList
  exact BitVec.toNat_add_of_lt (by change (scratch s).toNat + 10688 < 2^64; omega)

theorem record_offset_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (offsetField s).toNat = (scratch s).toNat + 10696 := by
  unfold offsetField
  have fit := entry.scratchExtent
  rw [BitVec.toNat_add, byteList_nat entry, show (8#64).toNat = 8 by rfl, Nat.mod_eq_of_lt (by omega)]

theorem length_field_nat {actual : Nat} {s : State} (entry : Entry actual s) :
    (lengthField s).toNat = (scratch s).toNat + 10704 := by
  unfold lengthField
  have fit := entry.scratchExtent
  rw [BitVec.toNat_add, byteList_nat entry, show (16#64).toNat = 16 by rfl, Nat.mod_eq_of_lt (by omega)]

theorem header_valid {actual : Nat} {s : State} (entry : Entry actual s) : (headerLoan s).Valid := by
  change (offsetField s).toNat + 16 ≤ 2^64
  rw [record_offset_nat entry]
  have fit := entry.scratchExtent
  omega

theorem input_valid {actual : Nat} {s : State} (entry : Entry actual s) : (input s).Valid := by
  change (byteList s + cachedOffset s).toNat + cachedLength s ≤ 2^64
  have bound := entry.scratchExtent
  have room := entry.recordExtent
  rw [BitVec.toNat_add, byteList_nat entry]
  have small : (scratch s).toNat + 10688 + (cachedOffset s).toNat ≤ 2^64 := by omega
  by_cases h : (scratch s).toNat + 10688 + (cachedOffset s).toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have empty : cachedLength s = 0 := by omega
    rw [empty, Nat.add_zero]
    exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

theorem id_valid {actual : Nat} {s : State} (entry : Entry actual s) : (idLoan s).Valid := by
  change (scratch s + 2264#64).toNat + 32 ≤ 2^64
  have fit := entry.scratchExtent
  rw [BitVec.toNat_add, show (2264#64).toNat = 2264 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

def stateSaved (s : State) : State := writeAt (pushed s 6) 28 (scratch s) (sitePC s.pc 8)
def offsetLoaded (s : State) : State := writeAt (stateSaved s) 19 10688 (sitePC s.pc 9)
def pointerLoaded (s : State) : State := writeAt (offsetLoaded s) 19 (byteList s) (sitePC s.pc 10)
def lengthLoaded (s : State) : State := writeAt (pointerLoaded s) 20 (s.mem.read64 (lengthField s)) (sitePC s.pc 11)
def adjustLength (s : State) : State := writeAt (lengthLoaded s) 2
  (s.mem.read64 (lengthField s) + 63#64) (sitePC s.pc 12)
def alignedLength (s : State) : State := writeAt (adjustLength s) 2
  (BitVec.ofNat 64 (length (cachedLength s))) (sitePC s.pc 13)
def beforeAction (s : State) : State := writeAt (alignedLength s) 1 kind (sitePC s.pc 14)
def actionEntryState (s : State) : State := writeAt (beforeAction s) 30 (actionResume s.pc) (actionPC s.pc)

def enterTrace (s : State) : List Access :=
  setupTrace s ++ [plain s 7, plain s 8, plain s 9, ⟨sitePC s.pc 10, some (lengthField s, 8), none⟩,
    plain s 11, plain s 12, plain s 13, plain s 14]

theorem length_in_header {actual : Nat} {s : State} (entry : Entry actual s) (j : Nat) (fits : j < 8) :
    (headerLoan s).Contains (lengthField s + BitVec.ofNat 64 j) := by
  have equality : lengthField s = offsetField s + 8#64 := by
    unfold lengthField offsetField
    rw [BitVec.add_assoc]
    rfl
  rw [equality, BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact offset_in (header_valid entry) (by change 8 + j < 16; omega)

theorem entryMemory_preserves {actual : Nat} {s : State} (entry : Entry actual s) {r : Region}
    (known : r ∈ readRegions s) {a : Address} (inside : r.Contains a) :
    (actionEntryState s).mem.cells a = s.mem.cells a := by
  have safe : ¬(stack s).Contains a := (entry.stacksApart r (.tail _ known)).1 a inside
  have size : (savedBytes s 6).length ≤ 96 := by
    rw [saved_length]
    decide
  have unchanged := stack_prefix_outside (s := s) entry size safe
  simpa only [actionEntryState, beforeAction, alignedLength, adjustLength, lengthLoaded, pointerLoaded,
    offsetLoaded, stateSaved, writeAt, pushed, State.writeReg64, State.setPC, State.setMem, stack, Discv5.Bucket.ARM64.stack] using unchanged

theorem prepare {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (enterTrace s) (actionEntryState s) := by
  have image : ImageLoaded s.pc (pushed s 6).mem := by
    simp only [pushed, State.setMem, State.writeReg64, State.setPC]
    change ImageLoaded s.pc (s.mem.writeBytes (stack s).base (savedBytes s 6))
    exact caller_image_after_pushes (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have h7 := write_site (s := pushed s 6) entry 7 image entry.running rfl 28 (scratch s)
    (eval_move (pushed s 6) 28 0 (by decide)) rfl
  have h8 := write_site (s := stateSaved s) entry 8 image entry.running rfl 19 10688
    (eval_constant _ 19 10688 (by decide)) rfl
  have h9 := write_site (s := offsetLoaded s) entry 9 image entry.running rfl 19 (byteList s)
    (add_gpr s.pc (offsetLoaded s) (.gpr 19) (.gpr 28) (.gpr 19)) rfl
  have bytes (j : Nat) (fits : j < 8) :
      (pointerLoaded s).mem.cells (lengthField s + BitVec.ofNat 64 j) =
        s.mem.cells (lengthField s + BitVec.ofNat 64 j) :=
    entryMemory_preserves entry (r := headerLoan s) (by simp [readRegions])
      (length_in_header entry j fits)
  have address : (pointerLoaded s).readReg64 (.gpr 19) + 16 = lengthField s := rfl
  have readable : (pointerLoaded s).mem.canRead (lengthField s) 8 = true :=
    (canRead_same _ _ bytes).trans entry.lengthRead
  have result : (program s.pc).evalInst instructions[10]! (pointerLoaded s) = lengthLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 16)) (pointerLoaded s) = _
    rw [load_gpr _ _ _ _ _ (address.symm ▸ readable), address, read64_same _ bytes]
    unfold lengthLoaded
    have edge := site_advance s.pc 10
    change writeAt (pointerLoaded s) 20 (s.mem.read64 (lengthField s)) (sitePC s.pc 10 + 4#64) = _
    rw [edge]
  have h10 := retire_body (current := pointerLoaded s) entry 10 image entry.running rfl result
  have h11 := write_site (s := lengthLoaded s) entry 11 image entry.running rfl 2
    (s.mem.read64 (lengthField s) + 63#64) (eval_add _ 2 20 63 (by decide)) rfl
  have masking : (program s.pc).evalInst instructions[12]! (adjustLength s) =
      writeAt (adjustLength s) 2 (BitVec.ofNat 64 (length (cachedLength s))) ((adjustLength s).pc + 4#64) := by
    have h := record_length_mask (cachedLength s) entry.lengthLimit
    rw [show BitVec.ofNat 64 (cachedLength s) = s.mem.read64 (lengthField s) by
      unfold cachedLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h
    change (writeAt (adjustLength s) 2 ((s.mem.read64 (lengthField s) + 63#64) &&& 0xfffffffffffffff8#64)
      ((adjustLength s).pc + 4#64)) = _
    rw [h]
  have h12 := write_site (s := adjustLength s) entry 12 image entry.running rfl 2 _ masking rfl
  have h13 := write_site (s := alignedLength s) entry 13 image entry.running rfl 1 kind
    (eval_constant _ 1 2 (by decide)) rfl
  have branch : (program s.pc).evalInst instructions[14]! (beforeAction s) = actionEntryState s := by
    change writeAt (beforeAction s) 30 (sitePC s.pc 14 + 4#64) (sitePC s.pc 14 + (-4184#64)) = _
    rw [site_advance, action_target]
    rfl
  have h14 := retire_body (current := beforeAction s) entry 14 image entry.running rfl branch
  have early := ((setup entry).append h7).append (h8.append h9)
  exact early.append (h10.append (h11.append (h12.append (h13.append h14))))

end Discv5.EmitFound.ARM64
