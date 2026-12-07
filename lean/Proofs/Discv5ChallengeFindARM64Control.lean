import Proofs.Discv5ChallengeFindARM64Prepare
import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

set_option maxHeartbeats 900000

theorem LoopState.transfer {initial s t : State} {i j : Site} {index count : Nat}
    (current : LoopState initial s i index count) (cursor : Cursor initial j t)
    (preserve : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 25 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    LoopState initial t j index count :=
  ⟨cursor, (preserve 19 (by decide) (by decide)).trans current.needle,
    (preserve 20 (by decide) (by decide)).trans current.endpoint,
    (preserve 21 (by decide) (by decide)).trans current.fallback,
    (preserve 22 (by decide) (by decide)).trans current.slot,
    (preserve 23 (by decide) (by decide)).trans current.count,
    (preserve 25 (by decide) (by decide)).trans current.clock⟩

theorem LoopState.scratch {initial s : State} {i j : Site} {index count : Nat}
    (current : LoopState initial s i index count) {r : BitVec 5} (v : Address)
    (tiny : r.toNat < 19)
    (cursor : Cursor initial j (writeAt s r v (sitePC initial.pc j))) :
    LoopState initial (writeAt s r v (sitePC initial.pc j)) j index count :=
  current.transfer cursor (fun q h _ => write_other s r q v _ (fun e => by rw [e] at h; omega))

theorem LoopState.pc {initial s : State} {i j : Site} {index count : Nat}
    (current : LoopState initial s i index count) (cursor : Cursor initial j (s.setPC (sitePC initial.pc j))) :
    LoopState initial (s.setPC (sitePC initial.pc j)) j index count :=
  current.transfer cursor (fun _ _ _ => rfl)

def clearEvent (s : State) (i : Nat) : Access :=
  ⟨sitePC s.pc 26, none, some (sentAddress s i, 8)⟩

theorem Cursor.clearAt {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 26 s) {i : Nat} (valid : i < slotCount)
    (atSlot : s.readReg64 (.gpr 22) = slotAddress (table initial) i) :
    let t := (s.setMem (clearSent initial s.mem i)).setPC (sitePC initial.pc 27)
    Replay initial.pc (returnPC initial) s [clearEvent initial i] t ∧ Cursor initial 27 t ∧
      t.mem = clearSent initial s.mem i := by
  let a := sentAddress initial i
  let t := (s.setMem (clearSent initial s.mem i)).setPC (sitePC initial.pc 27)
  have grant : s.mem.canWrite a 8 = true := by
    unfold Memory.canWrite
    rw [cursor.mem.perm]
    exact entry.markerWrite i valid
  have form : s.readReg64 (.gpr 22) + 64#64 = a := by rw [atSlot]; rfl
  have effect : (program initial.pc).evalInst instructions[26]! s = t := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.str .X64 (.gpr 31) (.Offset (.gpr 22) 64)) s = _
    rw [Discv5.Action.ARM64.store_gpr _ _ 31 22 64 (form.symm ▸ grant)]
    have pc : s.pc + 4#64 = sitePC initial.pc 27 := cursor.pc.symm ▸ site_add initial.pc 26 27 4#64 rfl
    change (s.setMem (s.mem.write64 (s.readReg64 (.gpr 22) + 64#64) 0)).setPC (s.pc + 4#64) = t
    rw [form, pc]
    rfl
  have obs : observe s instructions[26]! = clearEvent initial i := by
    change (⟨s.pc, none, some (s.readReg64 (.gpr 22) + 64#64, 8)⟩ : Access) = _
    rw [cursor.pc, form]
    rfl
  exact ⟨cursor.instruction entry effect obs, ⟨rfl, cursor.live, cursor.mem.clear valid, cursor.sp,
    cursor.frame.trans ⟨rfl, fun _ _ => rfl⟩⟩, rfl⟩

theorem Cursor.compareAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (left right : Reg)
    (code : instructions[i.val]! = .addSubShift .W64 .SUBS .xzr left right .LSL 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (sitePC initial.pc j) := by
    rw [code, eval_shared]
    change (Discv5.Action.ARM64.program initial.pc).evalInst (.addSubShift .W64 .SUBS .xzr left right .LSL 0) s = _
    rw [Discv5.Action.ARM64.compare_gpr]
    change (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ i j _ next]
  have obs : observe s instructions[i.val]! = event initial.pc i := by
    rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  exact ⟨cursor.instruction entry effect obs, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans (core_flags s _ _)⟩

theorem Cursor.condAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (cond : CondCode) (offset : Address) (taken : Bool) (code : instructions[i.val]! = .bCond cond offset)
    (test : ConditionHolds cond s.pstate = taken)
    (next : BitVec.ofNat 64 (4 * i.val) + (if taken then offset else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change (if ConditionHolds cond s.pstate then s.setPC (s.pc + offset) else s.advancePC) = _
    rw [test]
    cases taken <;>
      change s.setPC (s.pc + _) = _ <;>
      rw [cursor.pc, site_add _ i j _ (by simpa using next)]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem compare_hi (left right : Address) :
    ConditionHolds .HI (compareFlags left right) = decide (right.toNat < left.toNat) := by
  change ((compareFlags left right).c && !(compareFlags left right).z) = _
  rw [compare_carry]
  have zero : (compareFlags left right).z = (left == right) := Discv5.IPLAN.ARM64.cmp64_eq left right
  rw [zero]
  by_cases eq : left = right
  · subst right
    simp
  · have ne : left.toNat ≠ right.toNat := fun same => eq (BitVec.eq_of_toNat_eq same)
    rw [beq_eq_false_iff_ne.mpr eq]
    simp only [Bool.not_false, Bool.and_true]
    congr 1
    exact propext (by omega)

theorem compare_cs (left right : Address) :
    ConditionHolds .CS (compareFlags left right) = decide (right.toNat ≤ left.toNat) :=
  compare_carry left right

end Discv5.ChallengeFind.ARM64
