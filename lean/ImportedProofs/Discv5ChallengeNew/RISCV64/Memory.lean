import ImportedProofs.Discv5ChallengeNew.RISCV64.Control

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (read64_of_bytes saveLocations wordFold read_wordFold)

theorem saved_slots_distinct :
    ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by
  decide +kernel

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (savedMemory s).read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 :=
  read_wordFold _ _ _ _ _ included (fun other seen => saved_slots_distinct slot included other seen)

theorem saved_outside (s : CPU) (a : Addr)
    (apart : ∀ slot ∈ saveLocations, ∀ i : Fin 8, a ≠ frame s + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val) :
    (savedMemory s).read8 a = s.mem.read8 a := by
  have frameAll (xs : List (Reg × Nat)) (mem : Memory)
      (seen : ∀ slot ∈ xs, slot ∈ saveLocations) :
      (xs.foldl (wordFold (frame s) s.reg) mem).read8 a = mem.read8 a := by
    induction xs generalizing mem with
    | nil => rfl
    | cons slot rest step =>
      rw [List.foldl_cons, step _ (fun q hq => seen q (List.mem_cons_of_mem _ hq))]
      apply Crypto.ARM64.Imported.read8_write64_outside_ne
      exact apart slot (seen slot List.mem_cons_self)
  exact frameAll _ _ (fun _ h => h)

theorem saved_root (s : CPU)
    (apart : ∀ slot ∈ saveLocations, ∀ i j : Fin 8,
      s.reg 10 + 8#64 + BitVec.ofNat 64 i.val ≠ frame s + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 j.val) :
    (run prologueOps s).reg 19 = s.mem.read64 (s.reg 10 + 8#64) := by
  obtain ⟨_, _, _, _, _, root, _, _, _⟩ := prologue_effect s
  rw [root]
  exact read64_of_bytes _ _ _ (fun i => saved_outside s _ (fun slot seen j => apart slot seen i j))

set_option linter.unusedSimpArgs false in
theorem nonce_writes (s : CPU) :
    (run nonceOps s).mem = ((s.mem.write8 (s.reg 10) 0#8).write8 (s.reg 10 + 1#64) 1#8).write8
      (s.reg 10 + 2#64) 1#8 := by
  simp (config := {decide := true}) only [nonceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_advance, reg_put, reg_zero, reg_write, memory_put, memory_advance, Width.store,
    show ∀ x : Addr, x + (0 : Addr) = x from BitVec.add_zero, if_false, if_true,
    show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]
  rfl

set_option linter.unusedSimpArgs false in
theorem size_writes (s : CPU) :
    (run idNonceOps s).mem = (s.mem.write8 (s.reg 10) 0#8).write8 (s.reg 10 + 1#64) 24#8 := by
  simp (config := {decide := true}) only [idNonceOps, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_advance, reg_put, reg_zero, reg_write, memory_put, memory_advance, Width.store,
    show ∀ x : Addr, x + (0 : Addr) = x from BitVec.add_zero, if_false, if_true,
    show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]
  rfl

end Discv5.ChallengeNew.RISCV64
