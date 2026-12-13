import Proofs.HMACSHA256.RISCV64Borrowing
import Proofs.AES128CTR.RISCV64Linked

namespace Discv5.Imported.Secp256k1PointMul.RISCV64.MemoryView

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Width Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Classical

noncomputable def restrictPerm (scope : BorrowScope) (p : Addr)
    (perm : Option Arm64.Perm) : Option Arm64.Perm :=
  if scope.protected p then
    perm.map fun flags => { flags with w := flags.w && decide (scope.exclusive p) }
  else none

/-- Keep the values of all physical bytes and intersect the grants with the current call's scope. -/
noncomputable def restrictMem (scope : BorrowScope) (m : Memory) : Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) => (restrictPerm scope p perm, byte)⟩

noncomputable def view (scope : BorrowScope) (s : CPU) : CPU := s.write (restrictMem scope s.mem)

@[simp] theorem restricted_read8 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read8 p = m.read8 p := by
  unfold restrictMem Arm64.Memory.read8
  cases h : m.cells p <;> simp [h]

@[simp] theorem restricted_read32 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read32 p = m.read32 p := by
  simp only [Arm64.Memory.read32, restricted_read8]

@[simp] theorem restricted_read64 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, restricted_read8]

theorem restrict_write8 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v := by
  ext q
  by_cases eq : q = p
  · subst q
    simp only [restrictMem, Arm64.Memory.write8, Arm64.Memory.rawPerm]
    unfold restrictPerm
    split
    all_goals
      cases h : m.cells p with
      | none => simp
      | some pair => rcases pair with ⟨perm, old⟩; cases perm <;> simp
  · simp [restrictMem, Arm64.Memory.write8, eq]

@[simp] theorem restrict_write32 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 32) :
    restrictMem scope (m.write32 p v) = (restrictMem scope m).write32 p v := by
  simp only [Arm64.Memory.write32, restrict_write8]

@[simp] theorem restrict_write64 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 64) :
    restrictMem scope (m.write64 p v) = (restrictMem scope m).write64 p v := by
  simp only [Arm64.Memory.write64, restrict_write8]

private theorem scoped_read (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).r = ((m.perm p).r && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_exec (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).x = ((m.perm p).x && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_write (scope : BorrowScope) (m : Memory) (p : Addr) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases holds : scope.protected p
  · cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;>
        simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx,
          Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · have outside : ¬scope.exclusive p := fun hit => holds (.inr hit)
    cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, outside, Arm64.Perm.rwx]

theorem restricted_scope (scope : BorrowScope) (m : Memory) : ScopedPermissions scope (restrictMem scope m) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p h
  · rw [scoped_read] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_exec] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_write] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2

private theorem scoped_lazy (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).isLazyFree p = (m.isLazyFree p && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]

private theorem restricted_lazy_range {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).allNoLazyFree p n = m.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : scope.protected p := by simpa using held 0 (by omega)
    have rest : ∀ i < n, scope.protected (p + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held (1 + i) (by omega)
    simp only [Arm64.Memory.allNoLazyFree, scoped_lazy, first, decide_true, Bool.and_true, ih rest]

theorem restricted_read {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canRead p n = m.canRead p n := by
  have eq : (restrictMem scope m).allPerm (·.r) p n = m.allPerm (·.r) p n := by
    apply Bool.eq_iff_iff.mpr
    simp only [allPerm_true_iff, scoped_read, Bool.and_eq_true]
    exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩
  simp only [Arm64.Memory.canRead, eq, restricted_lazy_range held]

theorem restricted_write {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.exclusive (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canWrite p n = m.canWrite p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, scoped_write, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

theorem restricted_exec {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canExec p n = m.canExec p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canExec, allPerm_true_iff, scoped_exec, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

/- The permission view and its step/frame lemmas are adapted from the pinned
BlsFp6Mul RV64 permission-view proofs for the same abstract CPU and memory. -/
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.RISCV64 (memoryEvent)

@[simp] private theorem restrict_write8_eq (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v :=
  restrict_write8 scope m p v

@[simp] theorem view_regs (scope : BorrowScope) (s : CPU) : (view scope s).regs = s.regs := rfl
@[simp] theorem view_pc (scope : BorrowScope) (s : CPU) : (view scope s).pc = s.pc := rfl
@[simp] theorem view_mem (scope : BorrowScope) (s : CPU) : (view scope s).mem = restrictMem scope s.mem := rfl
@[simp] theorem view_register (scope : BorrowScope) (s : CPU) (r : Crypto.RISCV64.Reg) :
    (view scope s).reg r = s.reg r := rfl

private theorem scalar_view (scope : BorrowScope) (op : Crypto.RISCV64.Instruction) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  rcases op with ⟨op, width⟩
  cases op
  case load w d base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg]
  case store w r base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, view_register]
    split <;> rfl
  all_goals rfl

theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_view scope i s
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord =>
    simp [Op.step, view, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  | setIfZero | xorImmediate => rfl
  | branchNonnegative =>
    simp only [Op.step, view_register]
    split <;> rfl

private theorem width_store_outside (m : Memory) (addr p v : Addr) (w : Width)
    (outside : w.bytes ≤ (p - addr).toNat) : (w.store m addr v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply Crypto.ARM64.Imported.cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at outside
  | word => exact Crypto.ARM64.Imported.write32_cells_outside _ _ _ _ outside
  | double => exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside

private theorem scalar_frame (scope : BorrowScope) (s : CPU) (i : Crypto.RISCV64.Instruction)
    (rights : ∀ a ∈ i.observations s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (i.step s).mem.cells p = s.mem.cells p := by
  rcases i with ⟨op, width⟩
  cases op <;> simp only [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write]
  case store w src base off =>
    let addr := s.reg base + off
    have allowed := rights (.write addr w) (by simp [Crypto.RISCV64.Instruction.observations,
      Crypto.RISCV64.Op.accesses, addr])
    apply width_store_outside
    by_contra! hit
    exact outside (allowed.2.1 _ ⟨(p - addr).toNat, hit,
      (Crypto.ARM64.Imported.address_reconstruct addr p).symm⟩)
  case branch => split <;> rfl

theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_frame scope s i rights p outside
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate => rfl
  | branchNonnegative => simp only [Op.step]; split <;> rfl

end Discv5.Imported.Secp256k1PointMul.RISCV64.MemoryView
