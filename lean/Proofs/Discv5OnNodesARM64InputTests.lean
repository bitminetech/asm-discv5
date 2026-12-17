import Proofs.Discv5OnNodesARM64FrameSteps
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def idSizeNext (pos : Address) : Site :=
  if (!(decide (pos = 8#64))) then 111 else 11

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
    change (if !(compareFlags pos 8).z then t.setPC (sitePC initial.pc 10 + 404)
      else t.setPC (sitePC initial.pc 10 + 4#64)) = _
    rw [compare_zero,site_edge _ 10 111 _ rfl,site_edge _ 10 11 _ rfl]
    change (if (!(decide (pos = 8#64))) then t.setPC _ else t.setPC _) = _
    unfold idSizeState idSizeNext
    split <;> rfl
  have branch := retire_at (current := t) entry 10 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


def kindNext (pos : Address) : Site :=
  if (!(decide (pos = 2#64))) then 111 else 26

def kindState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 2)).setPC (sitePC base (kindNext pos))

def kindTrace (base : Address) := [mark base 24,mark base 25]

theorem kind_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) (count : s.readReg64 (.gpr 9) = pos) :
    Replay initial.pc (continuation initial) s (kindTrace initial.pc) (kindState initial.pc pos s) ∧
      Cursor initial (kindNext pos) (kindState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 2)).setPC (sitePC initial.pc 25)
  have effect : (program initial.pc).evalInst instructions[24]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 2)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 24 25 _ rfl]
  have cmp := retire_at (current := s) entry 24 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(24 : Site).val]! = mark initial.pc 24 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[25]! t = kindState initial.pc pos s := by
    change (if !(compareFlags pos 2).z then t.setPC (sitePC initial.pc 25 + 344)
      else t.setPC (sitePC initial.pc 25 + 4#64)) = _
    rw [compare_zero,site_edge _ 25 111 _ rfl,site_edge _ 25 26 _ rfl]
    change (if (!(decide (pos = 2#64))) then t.setPC _ else t.setPC _) = _
    unfold kindState kindNext
    split <;> rfl
  have branch := retire_at (current := t) entry 25 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩


end Discv5.OnNodes.ARM64
