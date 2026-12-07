import Proofs.Discv5OwnedKeyARM64Step
import Proofs.Discv5OwnedKeyARM64Loans
import Proofs.Discv5ByteEqualARM64Replay
import Requirements.Discv5ByteEqualARM64

namespace Discv5.OwnedKey.ARM64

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
      exact offset_in (callee_valid entry) bound
    have compatible := equal_compatible initial.pc (target initial.pc) before i
    simp only [List.map_cons, ← compatible.2]
    exact .next live (fun eq => entry.returnOutside (calleeCode initial) (by simp) (eq ▸ inside)) fetched (compatible.1.symm ▸ ih)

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

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.ARM64.Expected

def compareEvents (base left right : Address) (n : Nat) : List Access :=
  (Discv5.Model.ByteEqual.ARM64.callTrace (target base) left right n).map
    (fun e => ⟨e.1, e.2.map (fun a => (a, 1)), none⟩)

theorem branch_target (base : Address) : sitePC base 19 + (-17996#64) = target base := by
  change base + 76#64 + (-17996#64) = base - 0x4600#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem call_compare {initial s : State} (callee : CheckedCompare) (entry : Entry initial)
    (cursor : Cursor initial 19 s) (i : Candidate)
    (left : s.readReg64 .x0 = key initial)
    (right : s.readReg64 .x1 = nameAddress initial i)
    (length : s.readReg64 .x2 = keyLength initial)
    (sameSize : keyLength initial = BitVec.ofNat 64 (count i)) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (⟨sitePC initial.pc 19, none, none⟩ ::
        compareEvents initial.pc (key initial) (nameAddress initial i) (count i)) t ∧
      Cursor initial 20 t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (keyByte initial) (fun k => (tableKey i)[k]!) (count i) ∧
      ∀ r : BitVec 5, 5 < r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let entered := writeAt s 30 (sitePC initial.pc 20) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[19]! s = entered := by
    change writeAt s 30 (s.pc + 4#64) (s.pc + (-17996#64)) = _
    rw [cursor.pc, branch_target, site_add _ 19 20 4#64 rfl]
  have head := cursor.instruction entry branch
    (show observe s instructions[19]! = ⟨sitePC initial.pc 19, none, none⟩ from
      congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have eleft : entered.regs.read 0#5 = key initial :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = nameAddress initial i :=
    (write_other s 30 1 _ _ (by decide)).trans right
  have esize : (entered.regs.read 2#5).toNat = count i := by
    have eq : entered.regs.read 2#5 = keyLength initial :=
      (write_other s 30 2 _ _ (by decide)).trans length
    rw [eq, sameSize, count_nat]
  have emem : entered.mem = spilled initial := cursor.mem
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (target initial.pc) entered.mem
    rw [emem]
    exact callee_image_after_spill entry
  have aRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eleft, emem]
    exact fun k hi => (key_byte entry sameSize k hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    exact fun k hi => (names_byte entry i k hi).1
  have savedLink : entered.regs.read 30#5 = sitePC initial.pc 20 := write_same s 30 _ _ (by decide)
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (site : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * site.val) := by
    intro eq
    have fit := entry.callerValid
    change initial.pc.toNat + 128 ≤ 2^64 at fit
    have pcNat : (sitePC initial.pc 20).toNat = initial.pc.toNat + 80 := by
      change (initial.pc + 80#64).toNat = _
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change initial.pc.toNat + 80 < 2^64; omega)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * site.val)) :=
      offset_in (callee_valid entry) (by change 4 * site.val < 44; have := site.isLt; omega)
    have impossible : (sitePC initial.pc 20).toNat < (target initial.pc).toNat + 44 :=
      ((savedLink.symm.trans eq).symm ▸ calleePC).2
    rw [pcNat, callee_nat entry] at impossible
    have below := entry.calleeBelow
    omega
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, callee_valid entry, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      have valid := entry.inputValid
      unfold Region.Valid at valid ⊢
      rw [input_size sameSize] at valid
      exact valid
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      exact name_extent entry i
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink]
      exact (callerImage 20).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink]
      exact (callerImage 20).2.1
  obtain ⟨exec, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered image cursor.live aRead bRead
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have checkedCompletion : Discv5.Requirements.ByteEqual.ARM64.Completed entered t
      (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc (entered.regs.read 0#5)
        (entered.regs.read 1#5) (entered.regs.read 2#5).toNat) := ⟨exec, returned⟩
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
    apply congrArg (fun (bit : Bool) => if bit then 1 else 0)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro k
    apply imp_congr_right
    intro member
    have hi : k < count i := List.mem_range.mp member
    simp only []
    rw [(key_byte entry sameSize k hi).2, (names_byte entry i k hi).2]
  · intro r lo valid
    by_cases zr : r = 31#5
    · subst r
      rfl
    · exact (equal_read kept r lo zr).trans (write_other s 30 r _ _ valid)

end Discv5.OwnedKey.ARM64
