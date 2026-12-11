import ImportedProofs.Discv5HashRISCV64.PrefixAccess
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.Hash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (wordFold wordsInstr saveWordSequence read_wordFold read64_write64
  write64_keeps_slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 1000000

def savedMemory (s : CPU) : Memory := saveLocations.foldl (wordFold (wrapperFrame s) s.reg) s.mem

theorem save_mem (s : CPU) : (run saveOps s).mem = savedMemory s := by
  have opcodes : saveOps = (⟨.addi 2 2 (-448),2⟩ : Instruction) :: saveLocations.map wordsInstr := rfl
  rw [opcodes, Discv5.Reseed.RISCV64.run_cons, saveWordSequence, ← shifted]
  change saveLocations.foldl (wordFold ((shifted s).reg 2) (shifted s).reg) (shifted s).mem = _
  rw [shifted_sp]
  have kept (loc : Reg × Nat) (member : loc ∈ saveLocations) : (shifted s).reg loc.1 = s.reg loc.1 := by
    have distinct : ∀ loc ∈ saveLocations, loc.1 ≠ (2 : Reg) := by decide +kernel
    exact shifted_reg s loc.1 (distinct loc member)
  have foldSame (xs : List (Reg × Nat)) (member : ∀ loc ∈ xs, loc ∈ saveLocations) (mem : Memory) :
      xs.foldl (wordFold (wrapperFrame s) (shifted s).reg) mem =
        xs.foldl (wordFold (wrapperFrame s) s.reg) mem := by
    induction xs generalizing mem with
    | nil => rfl
    | cons loc rest ih =>
      simp only [List.foldl_cons, wordFold, kept _ (member _ List.mem_cons_self)]
      exact ih (fun a inside => member a (List.mem_cons_of_mem _ inside)) _
  rw [foldSame _ (fun _ h => h)]
  rfl

def headerMemory (s : CPU) : Memory :=
  (((savedMemory s).write64 (wrapperFrame s + 112#64) 328#64).write64 (wrapperFrame s + 120#64) 24#64).write64
    (wrapperFrame s + 128#64) (s.reg 11)

theorem arguments_mem (s : CPU) :
    (run argumentOps s).mem =
      ((s.mem.write64 (s.reg 2 + 112#64) 328#64).write64 (s.reg 2 + 120#64) 24#64).write64
        (s.reg 2 + 128#64) (s.reg 11) := by
  simp (config := {decide := true}) only [argumentOps,run,List.foldl_cons,List.foldl_nil,Instruction.step,
    Width.store, memory_put, memory_advance, memory_write, reg_put, reg_advance, reg_write, reg_zero,
    if_true, if_false]
  rfl

theorem prefix_mem (linked : LinkedImage) (s : CPU) :
    (prefixState linked s).mem = headerMemory s := by
  rw [prefixState,prefix_ops,Discv5.Reseed.RISCV64.run_append,arguments_mem,save_mem]
  have sp : (run saveOps s).reg 2 = wrapperFrame s := saved_regs s 2 |>.trans (shifted_sp s)
  have length : (run saveOps s).reg 11 = s.reg 11 := (saved_regs s 11).trans (shifted_reg s 11 (by decide))
  rw [sp,length]
  rfl

theorem headers (s : CPU) :
    (headerMemory s).read64 (wrapperFrame s + 112#64) = 328#64 ∧
    (headerMemory s).read64 (wrapperFrame s + 120#64) = 24#64 ∧
    (headerMemory s).read64 (wrapperFrame s + 128#64) = s.reg 11 := by
  unfold headerMemory
  refine ⟨?_,?_,read64_write64 _ _ _⟩
  · rw [write64_keeps_slot _ _ 112 128 _ (by decide) (by decide),
      write64_keeps_slot _ _ 112 120 _ (by decide) (by decide),read64_write64]
  · rw [write64_keeps_slot _ _ 120 128 _ (by decide) (by decide),read64_write64]

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (headerMemory s).read64 (wrapperFrame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  have limit : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 112 := by decide +kernel
  have extent := limit slot included
  unfold headerMemory
  rw [write64_keeps_slot _ _ slot.2 128 _ (.inl (by omega)) (by constructor <;> omega),
    write64_keeps_slot _ _ slot.2 120 _ (.inl (by omega)) (by constructor <;> omega),
    write64_keeps_slot _ _ slot.2 112 _ (.inl extent) (by constructor <;> omega)]
  apply read_wordFold _ _ _ _ _ included
  have disjoint : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact disjoint slot included

end Discv5.Hash.RISCV64
