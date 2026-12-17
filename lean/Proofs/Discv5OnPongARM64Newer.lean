import Proofs.Discv5OnPongARM64Version
namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

def staleNext (pos endAt : Address) : Site :=
  if decide (pos.toNat ≤ endAt.toNat) then 92 else 86

def staleState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (staleNext pos endAt))

def staleTrace (base : Address) := [mark base 84,mark base 85]

theorem stale_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 84 s) (count : s.readReg64 (.gpr 20) = pos)
    (bound : s.readReg64 (.gpr 9) = endAt) :
    Replay initial.pc (continuation initial) s (staleTrace initial.pc) (staleState initial.pc pos endAt s) ∧
      Cursor initial (staleNext pos endAt) (staleState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 85)
  have effect : (program initial.pc).evalInst instructions[84]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) (s.readReg64 (.gpr 9) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 84 85 _ rfl]
  have cmp := retire_at (current := s) entry 84 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(84 : Site).val]! = mark initial.pc 84 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[85]! t = staleState initial.pc pos endAt s := by
    change (if (!((compareFlags pos endAt).c && !(compareFlags pos endAt).z)) then t.setPC (sitePC initial.pc 85 + (28))
      else t.setPC (sitePC initial.pc 85 + 4#64)) = _
    have test : (!((compareFlags pos endAt).c && !(compareFlags pos endAt).z)) =
        decide (pos.toNat ≤ endAt.toNat) := by
      rw [compare_carry,compare_zero]
      by_cases h : pos = endAt
      · simp [h]
      have ne : pos.toNat ≠ endAt.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      by_cases low : pos.toNat < endAt.toNat
      · simp [Nat.not_le_of_gt low, Nat.le_of_lt low]
      · simp [h, Nat.le_of_not_gt low, show ¬ pos.toNat ≤ endAt.toNat by omega]
    rw [test,site_edge _ 85 92 _ rfl,site_edge _ 85 86 _ rfl]
    change (if decide (pos.toNat ≤ endAt.toNat) then t.setPC _ else t.setPC _) = _
    unfold staleState staleNext
    split <;> rfl
  have branch := retire_at (current := t) entry 85 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.OnPong.ARM64
