import ImportedProofs.Discv5HashRISCV64.LocalEffects

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access patchWord OrdinaryWordWrite savedGpr saved_put word_regs)

set_option maxRecDepth 1000000

def spillPC (base : Address) (i : Nat) : Address :=
  base + BitVec.ofNat 64 (2 + 2 * i)

def allocated (base sp : Address) (s : Machine) : Machine :=
  put (put (put s .nextPC (spillPC base 0)) .x2 (sp - 448#64)) .PC (spillPC base 0)

def spilled (base sp : Address) (physical value : Nat → Address) (s : Machine) : Nat → Machine
  | 0 => allocated base sp s
  | i + 1 => put (patchWord (put (spilled base sp physical value s i) .nextPC (spillPC base (i + 1)))
      (physical i) (value i)) .PC (spillPC base (i + 1))

theorem spilled_pc (base sp : Address) (physical value : Nat → Address) (s : Machine) (i : Nat) :
    (spilled base sp physical value s i).regs.get? .PC = some (spillPC base i) := by
  cases i <;> apply read_put

theorem spilled_sp (base sp : Address) (physical value : Nat → Address) (s : Machine) (i : Nat) :
    (spilled base sp physical value s i).regs.get? .x2 = some (sp - 448#64) := by
  induction i with
  | zero =>
    simp only [spilled, allocated, read_put_other _ _ _ _ (show Register.x2 ≠ .PC by decide)]
    exact read_put _ _ _
  | succ i ih =>
    change (put (patchWord (put (spilled base sp physical value s i) .nextPC _)
      (physical i) (value i)) .PC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact ih

private theorem saved_patch (s : Machine) (p v : Address) (i : Nat) :
    savedGpr (patchWord s p v) i = savedGpr s i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [savedGpr, word_regs]
  | _ + 13 => rfl

theorem spilled_saved (base sp : Address) (physical value : Nat → Address) (s : Machine) (i j : Nat) :
    savedGpr (spilled base sp physical value s i) j = savedGpr s j := by
  induction i with
  | zero =>
    simp only [spilled, allocated, saved_put .PC _ _ (.inl rfl),
      saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  | succ i ih =>
    simp only [spilled, saved_put .PC _ _ (.inl rfl), saved_patch,
      saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

theorem replay_spills {linked : LinkedImage} {base sp : Address} {s : Machine}
    (physical value : Nat → Address)
    (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some base)
    (stack : s.regs.get? .x2 = some sp)
    (mapped : ∀ i, i < 13 →
      let current := spilled base sp physical value s i
      FetchRights linked base current ∧
        OrdinaryWordWrite (put current .nextPC (spillPC base (i + 1)))
          (sp - 448#64 + BitVec.ofNat 64 (8 * i)) (physical i))
    (align : ∀ i, i < 13 → (sp - 448#64 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0)
    (registers : ∀ i, i < 13 → savedGpr s i = some (value i))
    (n : Nat) (bound : n ≤ 13) :
    ∃ trace, LocalReplay linked base s trace (spilled base sp physical value s n) ∧ trace.length = n + 1 := by
  induction n with
  | zero =>
    have next : fallingPC base (siteAt linked 0) = spillPC base 0 := by cases linked <;> exact congrArg (· + (2#64)) (BitVec.add_zero base)
    refine ⟨[observeSite base s (siteAt linked 0)], ?_, rfl⟩
    simpa only [spilled, allocated, readyState, next] using allocate rights pc stack
  | succ i ih =>
    have fit : i < 13 := by omega
    obtain ⟨earlier, replay, length⟩ := ih (by omega)
    obtain ⟨currentRights, grant⟩ := mapped i fit
    have new := spill_one i fit currentRights (spilled_pc base sp physical value s i)
      (spilled_sp base sp physical value s i) (align i fit)
      ((spilled_saved base sp physical value s i i).trans (registers i fit)) grant
    refine ⟨_, replay.append new, ?_⟩
    simp only [List.length_append, length, List.length_cons, List.length_nil]

end Discv5.Hash.RISCV64
