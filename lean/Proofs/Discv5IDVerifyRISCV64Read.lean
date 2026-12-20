import ImportedProofs.Discv5ReseedRISCV64.UserSHACall

namespace Discv5.IDVerify.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

private theorem span_eager (memory : Memory) (a : Addr) (n : Nat) :
    memory.allNoLazyFree a n = true ↔
      ∀ i < n, memory.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  induction n generalizing a with
  | zero => simp [Arm64.Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · intro ⟨head, tail⟩ i bound
      cases i with
      | zero => simpa using head
      | succ i =>
        rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact tail i (by omega)
    · intro eager
      refine ⟨by simpa using eager 0 (by omega), fun i bound => ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact eager (1 + i) (by omega)

theorem restore_read_with_permissions {before after : Memory} {address : Addr} {width : Width}
    (same : ∀ i < width.bytes,
      before.perm (address + BitVec.ofNat 64 i) = after.perm (address + BitVec.ofNat 64 i))
    (eager : ∀ i < width.bytes, before.isLazyFree (address + BitVec.ofNat 64 i) = false →
      after.isLazyFree (address + BitVec.ofNat 64 i) = false)
    (allowed : (Access.read address width).permitted before = true) :
    (Access.read address width).permitted after = true := by
  simp only [Access.permitted, Arm64.Memory.canRead, Bool.and_eq_true] at allowed ⊢
  obtain ⟨aligned, read, eagerBefore⟩ := allowed
  refine ⟨aligned, (Crypto.ARM64.Imported.allPerm_true_iff after (·.r) address width.bytes).mpr ?_,
    (span_eager after address width.bytes).mpr ?_⟩
  · intro i within
    rw [← same i within]
    exact (Crypto.ARM64.Imported.allPerm_true_iff before (·.r) address width.bytes).mp read i within
  · intro i within
    exact eager i within ((span_eager before address width.bytes).mp eagerBefore i within)

theorem restore_read_from_cells {before after : Memory} {address : Addr} {width : Width}
    (cells : ∀ i < width.bytes,
      after.cells (address + BitVec.ofNat 64 i) = before.cells (address + BitVec.ofNat 64 i))
    (allowed : (Access.read address width).permitted before = true) :
    (Access.read address width).permitted after = true := by
  apply restore_read_with_permissions _ _ allowed
  · intro i within
    simp only [Arm64.Memory.perm, cells i within]
  · intro i within prior
    simpa only [Arm64.Memory.isLazyFree, cells i within] using prior

end Discv5.IDVerify.RISCV64
