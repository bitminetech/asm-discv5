import Proofs.Discv5RequestMatchARM64Step
import Proofs.Discv5RequestMatchARM64Loans
import Proofs.Discv5ByteEqualARM64Replay
import Requirements.Discv5ByteEqualARM64

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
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

private theorem slot_compare_valid {initial : State} (entry : Entry initial) {index : Nat}
    (listed : index < slotCount) (ep : Bool) : (Region.mk (compareAddress initial index ep) 32).Valid := by
  have extent := table_valid entry
  change (table initial).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have inside : index * 152 < 2^64 := by omega
  have slotNat : (slotAddress (table initial) index).toNat = (table initial).toNat + index * 152 := by
    unfold slotAddress slotSize
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside, Nat.mod_eq_of_lt (by omega)]
  cases ep
  · change (slotAddress (table initial) index + 0#64).toNat + 32 ≤ 2^64
    rw [BitVec.add_zero, slotNat]
    omega
  · change (slotAddress (table initial) index + 72#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add, slotNat]
    change ((table initial).toNat + index * 152 + 72) % 2^64 + 32 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.ARM64.Expected

def comparedBytes (s : State) (index : Nat) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (slotData s index).endpoint else (slotData s index).nodeId

def queryBytes (s : State) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (query s).endpoint else (query s).nodeId

theorem call_compare {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (ep : Bool)
    (cursor : Cursor initial (callSite ep) s) (index : Nat) (listed : index < slotCount)
    (left : s.readReg64 .x0 = compareAddress initial index ep)
    (right : s.readReg64 .x1 = compareQuery initial ep)
    (length : s.readReg64 .x2 = 32#64) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (⟨sitePC initial.pc (callSite ep), none, none⟩ ::
        compareEvents initial.pc (compareAddress initial index ep) (compareQuery initial ep)) t ∧
      Cursor initial (resumeSite ep) t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (comparedBytes initial index ep) (queryBytes initial ep) 32 ∧
      ∀ i : BitVec 5, 5 < i.toNat → i ≠ 30#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let entered := writeAt s 30 (resume initial.pc ep) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[(callSite ep).val]! s = entered := by
    rw [call_opcode]
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + callDelta ep)) = _
    rw [cursor.pc, branch_target, branch_resume]
    rfl
  have head := cursor.instruction entry branch
    (show observe s instructions[(callSite ep).val]! = ⟨sitePC initial.pc (callSite ep), none, none⟩ by
      rw [call_opcode]
      exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have eleft : entered.regs.read 0#5 = compareAddress initial index ep :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = compareQuery initial ep :=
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
    cases ep
    · exact fun i hi => (table_compare_spill entry listed (off := 0) (by decide) i hi).1
    · exact fun i hi => (table_compare_spill entry listed (off := 72) (by decide) i hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    exact fun i hi => (query_spill entry ep i hi).1
  have savedLink : entered.regs.read 30#5 = resume initial.pc ep := write_same s 30 _ _ (by decide)
  have returnSite : resume initial.pc ep = sitePC initial.pc (resumeSite ep) := by cases ep <;> rfl
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (i : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * i.val) := by
    intro eq
    have caller : (callerCode initial).Contains (resume initial.pc ep) := by
      cases ep
      · exact offset_in entry.callerValid (by decide : 120 < 200)
      · exact offset_in entry.callerValid (by decide : 144 < 200)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * i.val)) :=
      offset_in entry.calleeValid (by change 4 * i.val < 44; have := i.isLt; omega)
    exact entry.separateCode _ calleePC ((savedLink.symm.trans eq) ▸ caller)
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, entry.calleeValid, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      exact slot_compare_valid entry listed ep
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      cases ep
      · exact entry.idValid
      · exact endpoint_valid entry
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage (resumeSite ep)).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage (resumeSite ep)).2.1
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
    exact ⟨returnVerified.trans returnSite, kept.status.trans cursor.live, kept.memory.trans emem, kept.stack.trans cursor.sp,
      cursor.frame.trans ((core_write s 30 _ _ (by decide)).trans (equal_frame kept))⟩
  · rw [eleft, eright, esize, emem] at value
    refine value.trans ?_
    apply congrArg (fun (bit : Bool) => if bit then 1 else 0)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro member
    have hi : i < 32 := List.mem_range.mp member
    simp only []
    have a : (spilled initial).read8 (compareAddress initial index ep + BitVec.ofNat 64 i) =
        comparedBytes initial index ep i := by
      cases ep
      · have same := (table_compare_spill entry listed (off := 0) (by decide) i hi).2
        change (spilled initial).read8 (slotAddress (table initial) index + 0#64 + BitVec.ofNat 64 i) =
          initial.mem.read8 (slotAddress (table initial) index + BitVec.ofNat 64 i)
        rw [BitVec.add_zero]
        change (spilled initial).read8 (slotAddress (table initial) index + 0#64 + BitVec.ofNat 64 i) =
          initial.mem.read8 (slotAddress (table initial) index + 0#64 + BitVec.ofNat 64 i) at same
        rwa [BitVec.add_zero] at same
      · exact (table_compare_spill entry listed (off := 72) (by decide) i hi).2
    have b : (spilled initial).read8 (compareQuery initial ep + BitVec.ofNat 64 i) = queryBytes initial ep i := by
      cases ep <;> exact (query_spill entry _ i hi).2
    rw [a, b]
  · intro i lo valid
    by_cases zr : i = 31#5
    · subst i
      rfl
    · exact (equal_read kept i lo zr).trans (write_other s 30 i _ _ valid)

end Discv5.RequestMatch.ARM64
