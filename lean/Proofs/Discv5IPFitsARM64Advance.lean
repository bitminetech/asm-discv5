import Proofs.Discv5IPFitsARM64SlotGate

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

private theorem sub_flag_result (a : Address) :
    (AddWithCarry64 a (~~~1#64) true).1 = a - 1#64 := by
  change (1#65 + ((~~~1#64).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~1#64 + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~1#64), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

def advanceSlot (base : Address) (s : State) : State :=
  let u := writeAt s 22 (s.readReg64 (.gpr 22) + 448) (sitePC base 54)
  let a := u.readReg64 (.gpr 23)
  (writeAt u 23 (a - 1) (sitePC base 55)).setPState (compareFlags a 1)

def advanceTrace (s : State) : List Access := [event s.pc 53, event s.pc 54, event s.pc 55]

theorem advance_slot {initial s : State} (entry : Entry initial) (cursor : Cursor initial 53 s)
    {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) (listed : i < slots) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 30 else 56) t ∧ LoopArgs initial t (i + 1) counts ∧
      trace.length = 3 ∧ TraceGranted initial trace ∧ trace = advanceTrace initial := by
  let base := initial.pc
  obtain ⟨add, c54⟩ := cursor.addAt (j := 54) entry 22 22 448 rfl (by decide) rfl rfl
  let u := writeAt s 22 (s.readReg64 (.gpr 22) + 448) (sitePC base 54)
  let a := u.readReg64 (.gpr 23)
  let v := advanceSlot base s
  have native : (program base).evalInst instructions[54]! u = v := by
    change (u.writeReg64 (.gpr 23) (AddWithCarry64 a (~~~1#64) true).1 |>.setPState
      (compareFlags a 1) |>.advancePC) = _
    rw [sub_flag_result]
    have next : u.pc + 4#64 = sitePC base 55 := site_add _ 54 55 _ (by decide)
    change ((u.writeReg64 (.gpr 23) (a - 1#64)).setPState (compareFlags a 1)).setPC (u.pc + 4#64) = _
    rw [next]
    rfl
  have obs : observe u instructions[54]! = event base 54 := rfl
  have sub := c54.instruction entry native obs
  have fc : CoreFrame u v := (core_write u 23 (a - 1) _ rfl).trans (core_flags _ _ _)
  have c55 : Cursor initial 55 v := ⟨rfl, c54.live, c54.mem, c54.sp, c54.frame.trans fc⟩
  have count : a = BitVec.ofNat 64 (slots - i) :=
    (write_other _ _ _ _ _ (by decide)).trans args.count
  have small : slots - i < 2^64 := by unfold slots; omega
  have select : ConditionHolds .NE v.pstate = decide (i + 1 < slots) := by
    change (!(compareFlags a 1).z) = _
    rw [compare_zero, count]
    have numeric : BitVec.ofNat 64 (slots - i) = (1 : Address) ↔ slots - i = 1 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      rfl
    change (!decide (BitVec.ofNat 64 (slots - i) = (1 : Address))) = _
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro left
      by_cases h : slots - i = 1
      · simp [numeric.mpr h] at left
      · exact decide_eq_true (by omega)
    · intro right
      have ahead := of_decide_eq_true right
      have h := show ¬ BitVec.ofNat 64 (slots - i) = (1 : Address) from fun eq => by have := numeric.mp eq; omega
      have dec : decide (BitVec.ofNat 64 (slots - i) = (1 : Address)) = false := decide_eq_false h
      rw [dec]
      rfl
  let dest : Site := if i + 1 < slots then 30 else 56
  have way : BitVec.ofNat 64 (4 * (55 : Site).val) +
      (if decide (i + 1 < slots) then (-100#64) else 4#64) = BitVec.ofNat 64 (4 * dest.val) := by
    unfold dest
    by_cases next : i + 1 < slots <;> simp [next] <;> decide
  obtain ⟨branch, next⟩ := c55.condAt (j := dest) entry .NE (-100) (decide (i + 1 < slots)) rfl select way
  have dec : a - 1#64 = BitVec.ofNat 64 (slots - (i + 1)) := by
    rw [count, show slots - i = (slots - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have pointerNext : s.readReg64 (.gpr 22) + 448#64 = slotBase initial (i + 1) := by
    rw [args.pointer, slotBase, slotBase, BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (i * stride) + BitVec.ofNat 64 448 = BitVec.ofNat 64 ((i + 1) * stride)
    rw [← BitVec.ofNat_add, show i * stride + 448 = (i + 1) * stride by unfold stride; omega]
  refine ⟨_, _, add.append (sub.append branch), next, ⟨?_, pointerNext, dec, args.tableCount, args.bucketCount, args.bits⟩, rfl,
    (TraceGranted.one (plain_granted entry 53)).append
      ((TraceGranted.one (plain_granted entry 54)).append (TraceGranted.one (plain_granted entry 55))), rfl⟩
  have keep := (args.args.write_other 22 (s.readReg64 (.gpr 22) + 448) (sitePC base 54) (by decide) (by decide) (by decide) (by decide)).write_other
    23 (a - 1) (sitePC base 55) (by decide) (by decide) (by decide) (by decide)
  exact ⟨keep.candidate, keep.bucket, keep.excluded, keep.base⟩

end Discv5.IPFits.ARM64
