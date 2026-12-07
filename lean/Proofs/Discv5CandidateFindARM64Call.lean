import Proofs.Discv5CandidateFindARM64Step
import Proofs.Discv5CandidateFindARM64Loans
import Proofs.Discv5ByteEqualARM64Replay
import Requirements.Discv5ByteEqualARM64

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem equal_compatible (base callee : Address) (s : State) (i : Fin 11) :
    let op := Discv5.Model.ByteEqual.ARM64.instructions[i.val]!
    ((program base).evalInst op s = (Discv5.Model.ByteEqual.ARM64.program callee).evalInst op s) ∧
    observe s op =
      (let e := Discv5.Model.ByteEqual.ARM64.observe op s
       ⟨e.1, e.2.map (fun a => (a, 1)), none⟩) := by
  have ix : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
    i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases ix with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]; exact ⟨rfl, rfl⟩

def compareEvents (base left right : Address) : List Access :=
  (Discv5.Model.ByteEqual.ARM64.callTrace (target base) left right 32).map
    (fun e => ⟨e.1, e.2.map (fun a => (a, 1)), none⟩)

theorem compareEvents_length (base left right : Address) :
    (compareEvents base left right).length = 229 := by
  rw [compareEvents, List.length_map, Discv5.Model.ByteEqual.ARM64.callTrace_length]

private theorem inline_equal {initial s t : State} {trace : List Discv5.Model.ByteEqual.ARM64.Observation}
    (entry : Entry initial)
    (callee : Discv5.Model.ByteEqual.ARM64.Replay (target initial.pc) s trace t) :
    Replay initial.pc (returnPC initial) s
      (trace.map (fun e => ⟨e.1, e.2.map (fun a => (a, 1)), none⟩)) t := by
  induction callee with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have bound : 4 * i.val < (calleeCode initial).size := by
      change 4 * i.val < 44
      have := i.isLt
      omega
    have inside : (calleeCode initial).Contains before.pc := by
      rw [atPC]
      exact offset_in entry.calleeValid bound
    have compatible := equal_compatible initial.pc (target initial.pc) before i
    simp only [List.map_cons, ← compatible.2]
    exact .next live (fun eq => entry.returnOutside.2 (eq ▸ inside)) fetched (compatible.1.symm ▸ ih)

private theorem equal_frame {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl) (allowed 4 rfl) (allowed 5 rfl)

private theorem equal_read {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t)
    (i : BitVec 5) (lo : 5 < i.toNat) (valid : i ≠ 31#5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have neq (j : BitVec 5) (small : j.toNat ≤ 5) : i ≠ j := by
    intro eq
    rw [eq] at lo
    omega
  simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr valid,
    Bool.false_eq_true, if_false] using kept.registers i
    (neq 0 (by decide)) (neq 1 (by decide)) (neq 2 (by decide))
    (neq 3 (by decide)) (neq 4 (by decide)) (neq 5 (by decide))

private theorem slot_id_valid {initial : State} (entry : Entry initial) {index : Nat}
    (listed : index < count initial) : (Region.mk (slotAddress (lookup initial) index) 32).Valid := by
  have extent := entry.tableValid
  have limit := entry.countLimit
  change (lookup initial).toNat + lookupSize ≤ 2^64 at extent
  change (slotAddress (lookup initial) index).toNat + 32 ≤ 2^64
  unfold lookupSize capacity arrayOffset slotSize at extent
  unfold capacity at limit
  unfold slotAddress arrayOffset slotSize
  have small : 56 + index * 112 < 2^64 := by omega
  have noWrap : (lookup initial).toNat + (56 + index * 112) < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  omega

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.ARM64.Expected

theorem call_compare {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (cursor : Cursor initial 19 s)
    (index : Nat) (listed : index < count initial)
    (left : s.readReg64 .x0 = slotAddress (lookup initial) index)
    (right : s.readReg64 .x1 = needle initial)
    (length : s.readReg64 .x2 = 32#64) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (⟨sitePC initial.pc 19, none, none⟩ ::
        compareEvents initial.pc (slotAddress (lookup initial) index) (needle initial)) t ∧
      Cursor initial 20 t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (slotData initial index) (request initial) 32 ∧
      ∀ i : BitVec 5, 5 < i.toNat → i ≠ 30#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let entered := writeAt s 30 (resume initial.pc) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[19]! s = entered := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-11532#64))) = _
    rw [cursor.pc, branch_target, branch_resume]
    rfl
  have head := cursor.instruction entry branch
    (show observe s instructions[19]! = ⟨sitePC initial.pc 19, none, none⟩ from
      congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have eleft : entered.regs.read 0#5 = slotAddress (lookup initial) index :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = needle initial :=
    (write_other s 30 1 _ _ (by decide)).trans right
  have esize : entered.regs.read 2#5 = 32#64 :=
    (write_other s 30 2 _ _ (by decide)).trans length
  have emem : entered.mem = spilled initial := cursor.mem
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (target initial.pc) entered.mem
    rw [emem]
    exact callee_image_after_pushes entry (by rw [saved_length]; decide)
  have aRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eleft, emem]
    exact fun i hi => (candidate_spill entry listed i hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    exact fun i hi => (needle_spill entry i hi).1
  have savedLink : entered.regs.read 30#5 = resume initial.pc := write_same s 30 _ _ (by decide)
  have returnSite : resume initial.pc = sitePC initial.pc 20 := rfl
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (i : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * i.val) := by
    intro eq
    have caller : (callerCode initial).Contains (resume initial.pc) :=
      offset_in entry.callerValid (by decide : 80 < 132)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * i.val)) :=
      offset_in entry.calleeValid (by change 4 * i.val < 44; have := i.isLt; omega)
    exact entry.separateCode _ calleePC ((savedLink.symm.trans eq) ▸ caller)
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, entry.calleeValid, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      exact slot_id_valid entry listed
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      exact entry.needleValid
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 20).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 20).2.1
  obtain ⟨exec, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered image cursor.live aRead bRead
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have checkedCompletion : Discv5.Requirements.ByteEqual.ARM64.Completed entered t
      (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc (entered.regs.read 0#5)
        (entered.regs.read 1#5) (entered.regs.read 2#5).toNat) :=
    ⟨exec, returned⟩
  have value := callee.reference entered t _ checkedEntry checkedCompletion
  change t.regs.read 0#5 = Discv5.Requirements.ByteEqual.ARM64.referenceResult entered at value
  unfold Discv5.Requirements.ByteEqual.ARM64.referenceResult Discv5.Requirements.ByteEqual.ARM64.left
    Discv5.Requirements.ByteEqual.ARM64.right Discv5.Requirements.ByteEqual.ARM64.count at value
  obtain ⟨returnVerified, kept, _⟩ := callee.abi entered t _ checkedEntry checkedCompletion
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have native := inline_equal entry exec
    rw [eleft, eright, esize] at native
    exact head.append native
  · change t.pc = entered.regs.read 30#5 at returnVerified
    rw [savedLink] at returnVerified
    exact ⟨returnVerified, kept.status.trans cursor.live, kept.memory.trans emem, kept.stack.trans cursor.sp,
      cursor.frame.trans ((core_write s 30 _ _ (by decide)).trans (equal_frame kept))⟩
  · rw [eleft, eright, esize, emem] at value
    refine value.trans ?_
    unfold Discv5.Reference.byteEqual
    congr 1
    simp only [List.all_eq_true, List.mem_range, show (32#64).toNat = 32 from rfl, beq_iff_eq]
    apply propext
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have a := (candidate_spill entry listed i hi).2
    have b := (needle_spill entry i hi).2
    rw [show (spilled initial).read8 (slotAddress (lookup initial) index + BitVec.ofNat 64 i) =
      (slotData initial index) i from a]
    rw [show (spilled initial).read8 (needle initial + BitVec.ofNat 64 i) = request initial i from b]
  · intro i lo valid
    by_cases zr : i = 31#5
    · subst i
      rfl
    · exact (equal_read kept i lo zr).trans (write_other s 30 i _ _ valid)

end Discv5.CandidateFind.ARM64
