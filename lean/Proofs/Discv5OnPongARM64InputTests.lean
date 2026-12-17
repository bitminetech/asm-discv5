import Proofs.Discv5OnPongARM64FrameSteps
namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def idSizeNext (pos : Address) : Site :=
  if (!(decide (pos = 8#64))) then 92 else 11

def idSizeState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 8)).setPC (sitePC base (idSizeNext pos))

def idSizeTrace (base : Address) := [mark base 9,mark base 10]

theorem idSize_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s) (count : s.readReg64 (.gpr 9) = pos) :
    Replay initial.pc (continuation initial) s (idSizeTrace initial.pc) (idSizeState initial.pc pos s) ∧
      Cursor initial (idSizeNext pos) (idSizeState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 8)).setPC (sitePC initial.pc 10)
  have effect : (program initial.pc).evalInst instructions[9]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 8)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 9 10 _ rfl]
  have cmp := retire_at (current := s) entry 9 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(9 : Site).val]! = mark initial.pc 9 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[10]! t = idSizeState initial.pc pos s := by
    change (if !(compareFlags pos 8).z then t.setPC (sitePC initial.pc 10 + 328)
      else t.setPC (sitePC initial.pc 10 + 4#64)) = _
    rw [compare_zero,site_edge _ 10 92 _ rfl,site_edge _ 10 11 _ rfl]
    change (if (!(decide (pos = 8#64))) then t.setPC _ else t.setPC _) = _
    unfold idSizeState idSizeNext
    split <;> rfl
  have branch := retire_at (current := t) entry 10 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


def kindNext (pos : Address) : Site :=
  if (!(decide (pos = 1#64))) then 74 else 36

def kindState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 1)).setPC (sitePC base (kindNext pos))

def kindTrace (base : Address) := [mark base 34,mark base 35]

theorem kind_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (count : s.readReg64 (.gpr 9) = pos) :
    Replay initial.pc (continuation initial) s (kindTrace initial.pc) (kindState initial.pc pos s) ∧
      Cursor initial (kindNext pos) (kindState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 1)).setPC (sitePC initial.pc 35)
  have effect : (program initial.pc).evalInst instructions[34]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 1)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 34 35 _ rfl]
  have cmp := retire_at (current := s) entry 34 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(34 : Site).val]! = mark initial.pc 34 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[35]! t = kindState initial.pc pos s := by
    change (if !(compareFlags pos 1).z then t.setPC (sitePC initial.pc 35 + 156)
      else t.setPC (sitePC initial.pc 35 + 4#64)) = _
    rw [compare_zero,site_edge _ 35 74 _ rfl,site_edge _ 35 36 _ rfl]
    change (if (!(decide (pos = 1#64))) then t.setPC _ else t.setPC _) = _
    unfold kindState kindNext
    split <;> rfl
  have branch := retire_at (current := t) entry 35 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


end Discv5.OnPong.ARM64
