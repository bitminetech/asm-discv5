import ImportedProofs.Discv5ReseedRISCV64.Prepare

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 21000
set_option maxHeartbeats 4500000

/-- Ordinary writes can clear a lazy-free flag. They cannot set one. -/
def KeepsEager (before after : Memory) : Prop :=
  ∀ a, before.isLazyFree a = false → after.isLazyFree a = false

theorem KeepsEager.trans {a b c : Memory} (left : KeepsEager a b) (right : KeepsEager b c) :
    KeepsEager a c := fun p eager => right p (left p eager)

theorem write8_eager (m : Memory) (target : Addr) (v : BitVec 8) :
    KeepsEager m (m.write8 target v) := by
  intro a eager
  by_cases same : a = target
  · subst a
    cases h : m.rawPerm target <;> simp [Arm64.Memory.isLazyFree, Arm64.Memory.write8, h]
  · simpa only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, if_neg same] using eager

theorem store_eager (w : Width) (m : Memory) (a v : Addr) : KeepsEager m (w.store m a v) := by
  cases w <;> simp only [Width.store, Arm64.Memory.write32, Arm64.Memory.write64]
  all_goals
    first | exact write8_eager _ _ _ |
      apply KeepsEager.trans _ (write8_eager _ _ _)
      repeat first | exact write8_eager _ _ _ | apply KeepsEager.trans _ (write8_eager _ _ _)

theorem step_eager (i : Instruction) (s : CPU) : KeepsEager s.mem (i.step s).mem := by
  obtain ⟨op, width⟩ := i
  cases op
  case store w src base offset => exact store_eager w _ _ _
  case branch => simp only [Instruction.step]; split <;> exact fun _ h => h
  all_goals exact fun _ h => h

theorem run_eager (code : List Instruction) (s : CPU) : KeepsEager s.mem (run code s).mem := by
  induction code generalizing s with
  | nil => exact fun _ h => h
  | cons i rest ih => exact (step_eager i s).trans (ih (i.step s))

theorem projection_eager (layout : TranslatedMemory) (native : RegisterMachine) (mem : Memory) :
    KeepsEager mem (projectedMemory layout native mem) := by
  classical
  intro a known
  simp only [projectedMemory, Arm64.Memory.isLazyFree]
  by_cases observed : layout.observed a
  · rw [if_pos observed]
    cases eq : mem.cells a with
    | none => simp [Arm64.Memory.rawPerm, eq]
    | some value =>
      rcases value with ⟨perms, bl⟩
      cases perms with
      | none => simp [Arm64.Memory.rawPerm, eq]
      | some p => simpa [Arm64.Memory.rawPerm, eq, Arm64.Memory.isLazyFree] using known
  · rw [if_neg observed]
    exact known

theorem copy_after_eager (layout : TranslatedMemory) (after : RegisterMachine) (s : CPU) :
    KeepsEager s.mem (copyAfter layout after s).mem :=
  (run_eager _ s).trans (projection_eager layout after (setupMemory s))

end Discv5.Reseed.RISCV64
