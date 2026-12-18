import ImportedProofs.Discv5OnHandshake.ARM64Gates
import ImportedProofs.Discv5OnHandshake.ARM64Args

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def badSignatureJump (v : Address) := !decide (v = 1)
def badSignatureTarget (v : Address) : Site := if badSignatureJump v then 99 else 56
def badSignatureTrace (base : Address) := [mark base 54, mark base 55]
def badSignatureState (base v : Address) (s : State) :=
  (s.setPState (compareFlags v 1)).setPC (sitePC base (badSignatureTarget v))

theorem badSignature_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 54 s) (arg : s.readReg64 (.gpr 9) = v) :
    Replay initial.pc (continuation initial) s (badSignatureTrace initial.pc)
      (badSignatureState initial.pc v s) ∧
    Cursor initial (badSignatureTarget v) (badSignatureState initial.pc v s) := by
  let t := (s.setPState (compareFlags v 1)).setPC (sitePC initial.pc 55)
  have cmp : (program initial.pc).evalInst instructions[54]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 1)).setPC (s.pc + 4) = _
    rw [arg,cur.pc,site_edge _ 54 55 _ rfl]
  have flags : (!t.pstate.z) = badSignatureJump v := congrArg Bool.not (compare_zero v 1)
  have jump : (program initial.pc).evalInst instructions[55]! t = badSignatureState initial.pc v s := by
    change (if !t.pstate.z then t.setPC (sitePC initial.pc 55 + 176)
      else t.setPC (sitePC initial.pc 55 + 4)) = _
    rw [flags,site_edge _ 55 99 _ rfl,site_edge _ 55 56 _ rfl]
    unfold badSignatureState badSignatureTarget
    cases badSignatureJump v <;> rfl
  have first := retire_at (current := s) entry 54 cur.image cur.live cur.pc cmp
  have second := retire_at (current := t) entry 55 cur.image cur.live rfl jump
  have both := first.append second
  change Replay _ _ _ [⟨s.pc,none,none⟩,mark initial.pc 55] _ at both
  rw [cur.pc] at both
  exact ⟨both,rfl,cur.live,cur.image⟩

end Discv5.OnHandshake.ARM64
