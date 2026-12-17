import Proofs.Discv5OnFindNodeARM64Range
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def kindNext (pos : Address) : Site :=
  if (!(decide (pos = 2#64))) then 101 else 15

def kindState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 2)).setPC (sitePC base (kindNext pos))

def kindTrace (base : Address) := [mark base 13,mark base 14]

theorem kind_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s) (count : s.readReg64 (.gpr 9) = pos) :
    Replay initial.pc (continuation initial) s (kindTrace initial.pc) (kindState initial.pc pos s) ∧
      Cursor initial (kindNext pos) (kindState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 2)).setPC (sitePC initial.pc 14)
  have effect : (program initial.pc).evalInst instructions[13]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 2)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 13 14 _ rfl]
  have cmp := retire_at (current := s) entry 13 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(13 : Site).val]! = mark initial.pc 13 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[14]! t = kindState initial.pc pos s := by
    change (if !(compareFlags pos 2).z then t.setPC (sitePC initial.pc 14 + 348)
      else t.setPC (sitePC initial.pc 14 + 4#64)) = _
    rw [compare_zero,site_edge _ 14 101 _ rfl,site_edge _ 14 15 _ rfl]
    change (if (!(decide (pos = 2#64))) then t.setPC _ else t.setPC _) = _
    unfold kindState kindNext
    split <;> rfl
  have branch := retire_at (current := t) entry 14 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
