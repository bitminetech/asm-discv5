import ImportedProofs.Discv5SendWhoareyouARM64.CTR

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

noncomputable def borrowMemory (scope : BorrowScope) (memory : Memory) : Memory := by
  classical
  exact Memory.ofFn memory.read8 fun p =>
    if scope.exclusive p then memory.rawPerm p
    else if scope.shared p then (memory.rawPerm p).map (fun perm => { perm with w := false })
    else none

theorem borrow_read8 (scope : BorrowScope) (memory : Memory) (p : BitVec 64) :
    (borrowMemory scope memory).read8 p = memory.read8 p := by
  unfold borrowMemory
  rfl

theorem borrow_read64 (scope : BorrowScope) (memory : Memory) (p : BitVec 64) :
    (borrowMemory scope memory).read64 p = memory.read64 p := by
  simp only [Memory.read64, borrow_read8]

theorem borrow_exclusive_cell (scope : BorrowScope) (memory : Memory) (p : BitVec 64)
    (exclusive : scope.exclusive p) (mapped : memory.cells p ≠ none) :
    (borrowMemory scope memory).cells p = memory.cells p := by
  classical
  cases h : memory.cells p with
  | none => exact (mapped h).elim
  | some cell =>
    rcases cell with ⟨permission, byte⟩
    simp [borrowMemory, exclusive, Memory.ofFn, Memory.rawPerm, Memory.read8, h]

theorem borrow_permissions (scope : BorrowScope) (memory : Memory) :
    ScopedPermissions scope (borrowMemory scope memory) := by
  classical
  constructor
  · intro p read
    by_cases exclusive : scope.exclusive p
    · exact .inr exclusive
    · by_cases shared : scope.shared p
      · exact .inl shared
      · simp [borrowMemory, exclusive, shared, Memory.perm, Memory.ofFn] at read
  · intro p executable
    by_cases exclusive : scope.exclusive p
    · exact .inr exclusive
    · by_cases shared : scope.shared p
      · exact .inl shared
      · simp [borrowMemory, exclusive, shared, Memory.perm, Memory.ofFn] at executable
  · intro p writes
    by_contra! notExclusive
    by_cases shared : scope.shared p
    · cases raw : memory.rawPerm p <;>
        simp [borrowMemory, notExclusive, shared, Memory.perm, Memory.ofFn, raw, Perm.rwx] at writes
    · simp [borrowMemory, notExclusive, shared, Memory.perm, Memory.ofFn] at writes

theorem borrow_readable (scope : BorrowScope) (memory : Memory) (p : BitVec 64)
    (held : scope.protected p) :
    (borrowMemory scope memory).canRead p 1 = memory.canRead p 1 := by
  classical
  by_cases exclusive : scope.exclusive p
  · cases h : memory.cells p with
    | none => simp [borrowMemory, exclusive, Memory.ofFn, Memory.rawPerm, Memory.canRead,
        Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, h]
    | some cell =>
      exact Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (by
        intro i hi
        have zi : i = 0 := by omega
        subst i
        simpa using borrow_exclusive_cell scope memory p exclusive (by simp [h]))
  · have shared := held.resolve_right exclusive
    cases h : memory.cells p with
    | none => simp [borrowMemory, exclusive, shared, Memory.ofFn, Memory.rawPerm, Memory.canRead,
        Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, h]
    | some cell =>
      rcases cell with ⟨perm, byte⟩
      cases perm <;> simp [borrowMemory, exclusive, shared, Memory.ofFn, Memory.rawPerm, Memory.canRead,
        Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, Perm.rwx, h]

theorem borrow_writable (scope : BorrowScope) (memory : Memory) (p : BitVec 64)
    (exclusive : scope.exclusive p) :
    (borrowMemory scope memory).canWrite p 1 = memory.canWrite p 1 := by
  classical
  cases h : memory.cells p with
  | none => simp [borrowMemory, exclusive, Memory.ofFn, Memory.rawPerm, Memory.canWrite,
      Memory.allPerm, Memory.perm, h]
  | some cell =>
    exact Crypto.ARM64.Imported.canWrite_cells_eq _ _ _ _ (by
      intro i hi
      have zi : i = 0 := by omega
      subst i
      simpa using
        borrow_exclusive_cell scope memory p exclusive (by simp [h]))

theorem borrow_rx (scope : BorrowScope) (memory : Memory) (p : BitVec 64)
    (held : scope.protected p) (rx : memory.perm p = some Perm.rx)
    (ready : memory.isLazyFree p = false) :
    (borrowMemory scope memory).perm p = some Perm.rx ∧
      (borrowMemory scope memory).isLazyFree p = false := by
  classical
  cases h : memory.cells p with
  | none => simp [Memory.perm, h] at rx
  | some cell =>
    rcases cell with ⟨permission, byte⟩
    by_cases exclusive : scope.exclusive p
    · simp only [Memory.perm, Memory.isLazyFree]
      rw [show (borrowMemory scope memory).cells p = some (permission, byte) from
        (borrow_exclusive_cell scope memory p exclusive (by simp [h])).trans h]
      simpa only [Memory.perm, Memory.isLazyFree, h] using And.intro rx ready
    · have shared := held.resolve_right exclusive
      cases permission <;> simp_all [borrowMemory, Memory.ofFn, Memory.rawPerm, Memory.perm,
        Memory.isLazyFree, Perm.rwx, Perm.rx]

theorem borrow_code (scope : BorrowScope) (memory : Memory) (program : Program)
    (loaded : program.CodeLoaded memory)
    (held : ∀ i < program.code.length, scope.protected (program.base + BitVec.ofNat 64 i)) :
    program.CodeLoaded (borrowMemory scope memory) := by
  rw [Crypto.ARM64.Imported.codeLoaded_iff] at loaded ⊢
  exact ⟨loaded.1, loaded.2.1, fun i hi => ⟨(borrow_read8 _ _ _).trans (loaded.2.2 i hi).1,
    borrow_rx _ _ _ (held i hi) (loaded.2.2 i hi).2.1 (loaded.2.2 i hi).2.2⟩⟩

end Discv5.SendWhoareyou.ARM64
