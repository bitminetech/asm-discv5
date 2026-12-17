import Proofs.Discv5OnFindNodeARM64ScanBounds
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def tooFarNext (pos : Address) : Site :=
  if decide (256 < pos.toNat) then 25 else 36

def tooFarState (base pos : Address) (s : State) :=
  (s.setPState (compareFlags pos 256)).setPC (sitePC base (tooFarNext pos))

def tooFarTrace (base : Address) := [mark base 34,mark base 35]

theorem tooFar_run {initial s : State} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (count : s.readReg64 (.gpr 24) = pos) :
    Replay initial.pc (continuation initial) s (tooFarTrace initial.pc) (tooFarState initial.pc pos s) ∧
      Cursor initial (tooFarNext pos) (tooFarState initial.pc pos s) := by
  let t := (s.setPState (compareFlags pos 256)).setPC (sitePC initial.pc 35)
  have effect : (program initial.pc).evalInst instructions[34]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 24)) 256)).setPC (s.pc + 4#64) = _
    rw [count,cur.pc,site_edge _ 34 35 _ rfl]
  have cmp := retire_at (current := s) entry 34 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(34 : Site).val]! = mark initial.pc 34 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[35]! t = tooFarState initial.pc pos s := by
    have high : ((compareFlags pos 256).c && !(compareFlags pos 256).z) = decide (256 < pos.toNat) := by
      rw [compare_carry,compare_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      change (256 ≤ pos.toNat ∧ pos ≠ 256#64) ↔ _
      rw [Ne,← BitVec.toNat_inj]
      change (256 ≤ pos.toNat ∧ ¬pos.toNat = 256) ↔ 256 < pos.toNat
      omega
    change (if (compareFlags pos 256).c && !(compareFlags pos 256).z then t.setPC (sitePC initial.pc 35 + (-40))
      else t.setPC (sitePC initial.pc 35 + 4#64)) = _
    rw [high,site_edge _ 35 25 _ rfl,site_edge _ 35 36 _ rfl]
    unfold tooFarState tooFarNext
    split <;> rfl
  have branch := retire_at (current := t) entry 35 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
