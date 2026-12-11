import Proofs.ARM64.NativeEqual

namespace Discv5.ARM64
open Arm64 Crypto.ARM64.Imported

private theorem store_outside (m : Arm64.Memory) (size : MemWidth) (base value p : BitVec 64)
    (outside : ∀ i < size.bytes, p ≠ base + BitVec.ofNat 64 i) :
    (m.writeSized size base value).cells p = m.cells p := by
  have zero : p ≠ base := by simpa using outside 0 (by cases size <;> decide)
  cases size <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, BitVec.add_zero] <;>
    repeat' first
    | rw [cells_write8_outside _ _ _ _ zero]
    | rw [cells_write8_outside _ _ _ _ (outside 1 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 2 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 3 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 4 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 5 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 6 (by decide))]
    | rw [cells_write8_outside _ _ _ _ (outside 7 (by decide))]

private theorem free_preserves_mem (op : Instr) (h : memoryFreeInstruction op = true) (s : State) (p : BitVec 64) :
    (execInstWithSvc noSyscalls op s).mem.cells p = s.mem.cells p := by
  simpa only [locality_setMem_self, locality_mem_setMem] using
    congrArg (fun t : State => t.mem.cells p) (memory_free_setMem op h s s.mem)

private theorem byte_is_written (obs : InstructionObservation) (base p : BitVec 64) (size i : Nat)
    (bound : i < size) (atByte : p = base + BitVec.ofNat 64 i)
    (access : (⟨true, base, size⟩ : DataAccess) ∈ obs.accesses) :
    (observedAccessEvent obs).writes p :=
  ⟨_, access, rfl, i, bound, atByte⟩

theorem ordinary_keeps_other_cells (op : Instr) (allowed : permittedInstruction op = true ∨ ∃ delta, op = .bl delta) (s : State) (p : BitVec 64)
    (outside : ¬ (observedAccessEvent (instructionObservation op s)).writes p) :
    (execInstWithSvc noSyscalls op s).mem.cells p = s.mem.cells p := by
  rcases allowed with permitted | ⟨_, rfl⟩
  · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at permitted
    all_goals try exact free_preserves_mem _ rfl s p
    all_goals simp only [execInstWithSvc, execLdr, execStr, execLdp, execStp]
    all_goals repeat' split
    all_goals try rfl
    all_goals simp only [mem_advance, locality_mem_writeReg64,
      locality_mem_setMem]
    all_goals repeat' rw [store_outside]
    all_goals intro i h eq
    all_goals apply outside
    all_goals apply byte_is_written _ _ p _ i h eq
    all_goals simp [instructionObservation, dataAccesses]
  · rfl


end Discv5.ARM64
