import Proofs.Discv5LookupAdvanceARM64Cycle

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def limitNext (pos : Address) : Site :=
  if decide (3 ≤ pos.toNat) then 61 else 46

def limitState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 3)).setPC (sitePC base (limitNext pos))

def limitTrace (base : Address) := [mark base 44,mark base 45]

theorem limit_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s) (count : s.readReg64 (.gpr 20) = pos) :
    Replay initial.pc (continuation initial) s (limitTrace initial.pc) (limitState initial.pc pos s) ∧
      Cursor initial (limitNext pos) (limitState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 3)).setPC (sitePC initial.pc 45)
  have effect : (program initial.pc).evalInst instructions[44]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) 3)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 44 45 _ rfl]
  have cmp := retire_at (current := s) entry 44 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(44 : Site).val]! = mark initial.pc 44 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[45]! t = limitState initial.pc pos s := by
    change (if (compareFlags pos 3).c then t.setPC (sitePC initial.pc 45 + 64)
      else t.setPC (sitePC initial.pc 45 + 4#64)) = _
    rw [compare_carry,site_edge _ 45 61 _ rfl,site_edge _ 45 46 _ rfl]
    change (if decide (3 ≤ pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold limitState limitNext
    split <;> rfl
  have branch := retire_at (current := t) entry 45 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.LookupAdvance.ARM64
