import Proofs.Discv5OnFindNodeARM64Kind
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def duplicateNext (pos endAt : Address) : Site :=
  if (decide (pos = endAt)) then 25 else 46

def duplicateState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (duplicateNext pos endAt))

def duplicateTrace (base : Address) := [mark base 44,mark base 45]

theorem duplicate_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s) (count : s.readReg64 (.gpr 12) = pos)
    (bound : s.readReg64 (.gpr 24) = endAt) :
    Replay initial.pc (continuation initial) s (duplicateTrace initial.pc) (duplicateState initial.pc pos endAt s) ∧
      Cursor initial (duplicateNext pos endAt) (duplicateState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 45)
  have effect : (program initial.pc).evalInst instructions[44]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 12)) (s.readReg64 (.gpr 24) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 44 45 _ rfl]
  have cmp := retire_at (current := s) entry 44 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(44 : Site).val]! = mark initial.pc 44 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[45]! t = duplicateState initial.pc pos endAt s := by
    change (if (compareFlags pos endAt).z then t.setPC (sitePC initial.pc 45 + (-80))
      else t.setPC (sitePC initial.pc 45 + 4#64)) = _
    rw [compare_zero,site_edge _ 45 25 _ rfl,site_edge _ 45 46 _ rfl]
    unfold duplicateState duplicateNext
    split <;> rfl
  have branch := retire_at (current := t) entry 45 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def mismatchNext (pos endAt : Address) : Site :=
  if !(decide (pos = endAt)) then 87 else 83

def mismatchState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (mismatchNext pos endAt))

def mismatchTrace (base : Address) := [mark base 81,mark base 82]

theorem mismatch_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 81 s) (count : s.readReg64 (.gpr 0) = pos)
    (bound : s.readReg64 (.gpr 24) = endAt) :
    Replay initial.pc (continuation initial) s (mismatchTrace initial.pc) (mismatchState initial.pc pos endAt s) ∧
      Cursor initial (mismatchNext pos endAt) (mismatchState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 82)
  have effect : (program initial.pc).evalInst instructions[81]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 24) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 81 82 _ rfl]
  have cmp := retire_at (current := s) entry 81 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(81 : Site).val]! = mark initial.pc 81 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[82]! t = mismatchState initial.pc pos endAt s := by
    change (if !(compareFlags pos endAt).z then t.setPC (sitePC initial.pc 82 + (20))
      else t.setPC (sitePC initial.pc 82 + 4#64)) = _
    rw [compare_zero,site_edge _ 82 87 _ rfl,site_edge _ 82 83 _ rfl]
    unfold mismatchState mismatchNext
    split <;> rfl
  have branch := retire_at (current := t) entry 82 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
