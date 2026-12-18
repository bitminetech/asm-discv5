import Proofs.Discv5DeriveKeysDescriptor

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

/-- The 752-byte work area excludes saved registers and the child's own stack. -/
inductive Stage where
  | secret | salt | extract | label | ids | expand

def Stage.update (m : Memory) (p : Address) : Stage → Memory
  | .secret => putHeader m p 64 33
  | .salt => putHeader m (p + 64#64) 88 63
  | .extract => putHeader (m.write64 (p + 152#64) 136) (p + 288#64) 56 32
  | .label => putHeader m (p + 344#64) 120 90
  | .ids => m
  | .expand =>
    putHeader ((m.write64 (p + 464#64) 32).write64 (p + 472#64) 224) (p + 696#64) 56 0

def Stage.fields (m : Memory) (p : Address) : Stage → Prop
  | .secret => Header m p 64 33
  | .salt => Header m (p + 64#64) 88 63
  | .extract => Header m (p + 288#64) 56 32 ∧ m.read64 (p + 152#64) = 136
  | .label => Header m (p + 344#64) 120 90
  | .ids => True
  | .expand => Header m (p + 696#64) 56 0 ∧ m.read64 (p + 464#64) = 32 ∧
      m.read64 (p + 472#64) = 224

def Stage.writes (off : Nat) : Stage → Prop
  | .secret => off < 24
  | .salt => 64 ≤ off ∧ off < 88
  | .extract => (152 ≤ off ∧ off < 160) ∨ (288 ≤ off ∧ off < 312)
  | .label => 344 ≤ off ∧ off < 368
  | .ids => False
  | .expand => (464 ≤ off ∧ off < 480) ∨ (696 ≤ off ∧ off < 720)

theorem Stage.contained (b : Stage) (off : Nat) (hit : b.writes off) : off < 752 := by
  cases b <;> simp only [Stage.writes] at hit <;> omega

private theorem header_later (m : Memory) (p q size count : Address)
    (sep : ∀ i : Fin 8, 24 ≤ (p + BitVec.ofNat 64 i.val - q).toNat) :
    (putHeader m q size count).read64 p = m.read64 p :=
  read64_eq_of_cells _ fun i => putHeader_outside _ _ _ _ _ (sep i)

theorem Stage.initialized (b : Stage) (m : Memory) (p : Address) :
    b.fields (b.update m p) p := by
  have small (i : Fin 8) : (BitVec.ofNat 64 i.val).toNat < 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact i.isLt
  cases b with
  | ids => trivial
  | secret | salt | label => exact putHeader_valid _ _ _ _
  | extract =>
    refine ⟨putHeader_valid _ _ _ _, ?_⟩
    rw [Stage.update, header_later, stored]
    intro i
    have := small i
    bv_omega
  | expand =>
    refine ⟨putHeader_valid _ _ _ _, ?_, ?_⟩
    · rw [Stage.update, header_later, read_before, stored]
      all_goals
        intro i
        have := small i
        bv_omega
    · rw [Stage.update, header_later, stored]
      intro i
      have := small i
      bv_omega

theorem Stage.untouched (b : Stage) (m : Memory) (p a : Address)
    (outside : ¬ b.writes (a - p).toNat) :
    (b.update m p).cells a = m.cells a := by
  cases b <;> simp only [Stage.writes] at outside
  · exact putHeader_outside _ _ _ _ _ (by omega)
  · rw [Stage.update, putHeader_outside]
    bv_omega
  · rw [Stage.update, putHeader_outside, write64_cells_outside] <;> bv_omega
  · rw [Stage.update, putHeader_outside]
    bv_omega
  · rfl
  · rw [Stage.update, putHeader_outside, write64_cells_outside, write64_cells_outside] <;> bv_omega

structure Updated (b : Stage) (m n : Memory) (p : Address) : Prop where
  initialized : b.fields n p
  unchanged : ∀ a, ¬ b.writes (a - p).toNat → n.cells a = m.cells a

theorem Stage.updated (b : Stage) (m : Memory) (p : Address) :
    Updated b m (b.update m p) p := ⟨b.initialized m p, b.untouched m p⟩

end Discv5.DeriveKeys
