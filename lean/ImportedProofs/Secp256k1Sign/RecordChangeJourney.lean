import ImportedProofs.Secp256k1Sign.RecordChangePhases

namespace Discv5.RecordChange

structure Journey (α : Type) where
  start : Block → α
  sign : Block → α
  undo : α
  rollback : Block → α
  publish : Block → α
  last : α

variable {α : Type}

def Journey.atBlock (j : Journey α) (b : Block) : α :=
  match b with
  | .increment | .build | .call .build | .status => j.sign b
  | .decrement => j.undo
  | .restore | .call .restore => j.rollback b
  | .emit | .call .emit | .done => j.publish b
  | .exit => j.last
  | _ => j.start b

structure Journey.Valid (j : Journey α) (P : α → Block → Prop) (ep : Bool) (r : Result) : Prop where
  start : ∀ b ∈ prefixBlocks ep, P (j.start b) b
  sign : r ≠ .full → ∀ b ∈ signingBlocks, P (j.sign b) b
  undo : r = .failed → P j.undo .decrement
  rollback : r ≠ .published → ∀ b ∈ rollbackBlocks, P (j.rollback b) b
  publish : r = .published → ∀ b ∈ publishBlocks, P (j.publish b) b
  last : P j.last .exit

end Discv5.RecordChange

namespace Discv5.RecordBuild.Change

open Discv5.RecordChange (Block Result path Journey prefixBlocks suffixBlocks signingBlocks
  publishBlocks rollbackBlocks)

theorem all_positions {α : Type} {j : Journey α} {P : α → Block → Prop} {ep : Bool} {r : Result}
    (v : j.Valid P ep r) (b : Block) (hb : b ∈ path ep r) : P (j.atBlock b) b := by
  rw [phase_order, List.mem_append, List.mem_append, List.mem_singleton] at hb
  rcases hb with (first | mid) | rfl
  · have h := v.start b first
    cases ep <;> simp [prefixBlocks] at first
    · rcases first with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
    · rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · have sign (hr : r ≠ .full) (bs : b ∈ signingBlocks) : P (j.atBlock b) b := by
      have h := v.sign hr b bs
      simp [signingBlocks] at bs
      rcases bs with rfl | rfl | rfl | rfl <;> exact h
    have rollback (hr : r ≠ .published) (bs : b ∈ rollbackBlocks) : P (j.atBlock b) b := by
      have h := v.rollback hr b bs
      simp [rollbackBlocks] at bs
      rcases bs with rfl | rfl <;> exact h
    cases r with
    | full => exact rollback (by decide) mid
    | failed =>
      simp only [suffixBlocks,List.mem_append,List.mem_singleton] at mid
      rcases mid with (bs | rfl) | bs
      · exact sign (by decide) bs
      · exact v.undo rfl
      · exact rollback (by decide) bs
    | published =>
      rcases List.mem_append.mp mid with bs | bs
      · exact sign (by decide) bs
      · have h := v.publish rfl b bs
        simp [publishBlocks] at bs
        rcases bs with rfl | rfl | rfl <;> exact h
  · exact v.last

end Discv5.RecordBuild.Change
