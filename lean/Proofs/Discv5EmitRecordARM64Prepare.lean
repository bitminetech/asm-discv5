import Proofs.Discv5EmitRecordARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance load_gpr)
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
    ((BitVec.ofNat 64 n + 31#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (length n) := by
  have finite : ∀ x : Fin 301,
      ((BitVec.ofNat 64 x.val + 31#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (length x.val) := by
    decide +kernel
  exact finite ⟨n, Nat.lt_succ_of_le fit⟩

theorem context_valid {actual : Nat} {s : State} (entry : Entry actual s) : (contextWord s).Valid := by
  change (s.readReg64 .x0 + 8#64).toNat + 8 ≤ 2^64
  have fits := entry.scratchValid
  rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem read_state_valid {actual : Nat} {s : State} (entry : Entry actual s) : (readState s).Valid := by
  change (stateAddress s + 184#64).toNat + (cachedLength s + 8) ≤ 2^64
  have fits := entry.stateValid
  rw [BitVec.toNat_add, show (184#64).toNat = 184 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem input_valid {actual : Nat} {s : State} (entry : Entry actual s) : (input s).Valid := by
  change (stateAddress s + 192#64).toNat + cachedLength s ≤ 2^64
  have fits := entry.stateValid
  by_cases empty : cachedLength s = 0
  · have h := (stateAddress s + 192#64).isLt
    omega
  · rw [BitVec.toNat_add, show (192#64).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega

def stateSaved (s : State) : State := writeAt (pushed s 6) 28 (s.readReg64 .x0) (sitePC s.pc 8)
def pointerLoaded (s : State) : State := writeAt (stateSaved s) 19 (stateAddress s) (sitePC s.pc 9)
def lengthLoaded (s : State) : State := writeAt (pointerLoaded s) 20 (s.mem.read64 (lengthField s)) (sitePC s.pc 10)
def adjustLength (s : State) : State := writeAt (lengthLoaded s) 2
  (s.mem.read64 (lengthField s) + 31#64) (sitePC s.pc 11)
def alignedLength (s : State) : State := writeAt (adjustLength s) 2
  (BitVec.ofNat 64 (length (cachedLength s))) (sitePC s.pc 12)
def beforeAction (s : State) : State := writeAt (alignedLength s) 1 kind (sitePC s.pc 13)
def actionEntryState (s : State) : State := writeAt (beforeAction s) 30 (actionResume s.pc) (actionPC s.pc)

def enterTrace (s : State) : List Access :=
  setupTrace s ++ [plain s 7, ⟨sitePC s.pc 8, some (stateField s, 8), none⟩,
    ⟨sitePC s.pc 9, some (lengthField s, 8), none⟩, plain s 10, plain s 11, plain s 12, plain s 13]

theorem entryMemory_preserves {actual : Nat} {s : State} (entry : Entry actual s) {r : Region}
    (known : r ∈ readRegions s) {a : Address} (inside : r.Contains a) :
    (actionEntryState s).mem.cells a = s.mem.cells a := by
  have safe : ¬(stack s).Contains a := (entry.stacksApart r (.tail _ known)).1 a inside
  have size : (savedBytes s 6).length ≤ 96 := by
    rw [saved_length]
    decide
  have unchanged := stack_prefix_outside (s := s) entry size safe
  simpa only [actionEntryState, beforeAction, alignedLength, adjustLength, lengthLoaded, pointerLoaded,
    stateSaved, writeAt, pushed, State.writeReg64, State.setPC, State.setMem, stack, Discv5.Bucket.ARM64.stack] using unchanged

theorem prepare {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (enterTrace s) (actionEntryState s) := by
  have image : ImageLoaded s.pc (pushed s 6).mem := by
    simp only [pushed, State.setMem, State.writeReg64, State.setPC]
    change ImageLoaded s.pc (s.mem.writeBytes (stack s).base (savedBytes s 6))
    exact caller_image_after_pushes (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have h7 := write_site (s := pushed s 6) entry 7 image entry.running rfl 28 (s.readReg64 .x0)
    (eval_move (pushed s 6) 28 0 (by decide)) rfl
  have bytes8 (j : Nat) (fits : j < 8) :
      (stateSaved s).mem.cells (stateField s + BitVec.ofNat 64 j) =
        s.mem.cells (stateField s + BitVec.ofNat 64 j) :=
    entryMemory_preserves entry (r := contextWord s) (by simp [readRegions])
      (offset_in (context_valid entry) fits)
  have address8 : (stateSaved s).readReg64 (.gpr 28) + 8 = stateField s := rfl
  have read8 : (stateSaved s).mem.canRead (stateField s) 8 = true :=
    (canRead_same _ _ bytes8).trans entry.contextRead
  have result8 : (program s.pc).evalInst instructions[8]! (stateSaved s) = pointerLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 28) 8)) (stateSaved s) = _
    rw [load_gpr _ _ _ _ _ (address8.symm ▸ read8)]
    rw [address8, read64_same _ bytes8]
    unfold pointerLoaded
    have edge := site_advance s.pc 8
    change writeAt (stateSaved s) 19 (stateAddress s) (sitePC s.pc 8 + 4#64) = _
    rw [edge]
  have h8 := retire_body (current := stateSaved s) entry 8 image entry.running rfl result8
  have bytes9 (j : Nat) (fits : j < 8) :
      (pointerLoaded s).mem.cells (lengthField s + BitVec.ofNat 64 j) =
        s.mem.cells (lengthField s + BitVec.ofNat 64 j) :=
    entryMemory_preserves entry (r := readState s) (by simp [readRegions])
      (offset_in (read_state_valid entry) (by change j < cachedLength s + 8; omega))
  have address9 : (pointerLoaded s).readReg64 (.gpr 19) + 184 = lengthField s := rfl
  have read9 : (pointerLoaded s).mem.canRead (lengthField s) 8 = true :=
    (canRead_same _ _ bytes9).trans entry.lengthRead
  have result9 : (program s.pc).evalInst instructions[9]! (pointerLoaded s) = lengthLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 184)) (pointerLoaded s) = _
    rw [load_gpr _ _ _ _ _ (address9.symm ▸ read9)]
    rw [address9, read64_same _ bytes9]
    unfold lengthLoaded
    have edge := site_advance s.pc 9
    change writeAt (pointerLoaded s) 20 (s.mem.read64 (lengthField s)) (sitePC s.pc 9 + 4#64) = _
    rw [edge]
  have h9 := retire_body (current := pointerLoaded s) entry 9 image entry.running rfl result9
  have h10 := write_site (s := lengthLoaded s) entry 10 image entry.running rfl 2
    (s.mem.read64 (lengthField s) + 31#64) (eval_add _ 2 20 31 (by decide)) rfl
  have masking : (program s.pc).evalInst instructions[11]! (adjustLength s) =
      writeAt (adjustLength s) 2 (BitVec.ofNat 64 (length (cachedLength s))) ((adjustLength s).pc + 4#64) := by
    have h := record_length_mask (cachedLength s) entry.lengthLimit
    rw [show BitVec.ofNat 64 (cachedLength s) = s.mem.read64 (lengthField s) by
      unfold cachedLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h
    change (writeAt (adjustLength s) 2 ((s.mem.read64 (lengthField s) + 31#64) &&& 0xfffffffffffffff8#64)
      ((adjustLength s).pc + 4#64)) = _
    rw [h]
  have h11 := write_site (s := adjustLength s) entry 11 image entry.running rfl 2 _ masking rfl
  have h12 := write_site (s := alignedLength s) entry 12 image entry.running rfl 1 kind
    (eval_constant _ 1 5 (by decide)) rfl
  have branch : (program s.pc).evalInst instructions[13]! (beforeAction s) = actionEntryState s := by
    change writeAt (beforeAction s) 30 (sitePC s.pc 13 + 4#64) (sitePC s.pc 13 + (-4068#64)) = _
    rw [site_advance, action_target]
    rfl
  have h13 := retire_body (current := beforeAction s) entry 13 image entry.running rfl branch
  exact (setup entry).append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append h13))))))

end Discv5.EmitRecord.ARM64
