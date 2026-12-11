import ImportedProofs.Discv5MessageDecrypt.ARM64.Link
import Proofs.SHA512Blocks.ARM64PermissionReplay

namespace Discv5.MessageDecrypt.ARM64

open Arm64
open Crypto.Baseline (BorrowScope Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)

/-- A subcall's logical permissions remove unborrowed addresses and writes to shared
bytes. No page protection operation takes place in the native execution. -/
noncomputable def viewPermission (scope : BorrowScope) (memory : Memory) (p : BitVec 64) : Option Perm := by
  classical
  exact if scope.protected p then
    some ⟨(memory.perm p).r, (memory.perm p).w && decide (scope.exclusive p),
      (memory.perm p).x, false, true⟩ else none

noncomputable def viewMemory (scope : BorrowScope) (memory : Memory) : Memory :=
  Memory.ofFn memory.read8 (viewPermission scope memory)

theorem viewMemory_perm (scope : BorrowScope) (memory : Memory) (p : BitVec 64) :
    (viewMemory scope memory).perm p = viewPermission scope memory p := by
  classical
  by_cases on : scope.protected p <;>
    simp [viewMemory, viewPermission, on, Memory.ofFn, Memory.perm, Perm.rwx]

theorem viewMemory_scoped (scope : BorrowScope) (memory : Memory) :
    ScopedPermissions scope (viewMemory scope memory) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    rw [viewMemory_perm] at read
    by_cases on : scope.protected p
    · exact on
    · simp [viewPermission, on] at read
  · intro p exec
    rw [viewMemory_perm] at exec
    by_cases on : scope.protected p
    · exact on
    · simp [viewPermission, on] at exec
  · intro p write
    rw [viewMemory_perm] at write
    by_cases off : scope.exclusive p
    · exact off
    · by_cases on : scope.protected p <;>
        simp [viewPermission, on, off] at write

theorem viewMemory_refines (scope : BorrowScope) (memory : Memory)
    (stable : ∀ p, scope.protected p → memory.isLazyFree p = false) :
    PermissionRefines scope.protected (viewMemory scope memory) memory := by
  classical
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, stable⟩
  · intro p on bit
    simpa [viewMemory_perm, viewPermission, on] using bit
  · intro p on bit
    by_cases exclusive : scope.exclusive p
    · simpa [viewMemory_perm, viewPermission, on, exclusive] using bit
    · simp [viewMemory_perm, viewPermission, on, exclusive] at bit
  · intro p on bit
    simpa [viewMemory_perm, viewPermission, on] using bit

theorem viewMemory_readable {scope : BorrowScope} {memory : Memory} {span : Region}
    (grant : Readable memory span) (held : ∀ p, span.Contains p → scope.protected p) :
    Readable (viewMemory scope memory) span := by
  refine ⟨grant.valid, ?_⟩
  intro p inside
  have accessible := grant.bytes p inside
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true] at accessible ⊢
  classical
  have live : (viewMemory scope memory).isLazyFree p = false := by
    simp [viewMemory, viewPermission, Memory.isLazyFree, Memory.ofFn, held p inside]
  simpa [viewMemory_perm, viewPermission, held p inside, live] using (Bool.and_eq_true_iff.mp accessible).1

theorem viewMemory_writable {scope : BorrowScope} {memory : Memory} {span : Region}
    (grant : Writable memory span) (held : ∀ p, span.Contains p → scope.exclusive p) :
    Writable (viewMemory scope memory) span := by
  have protect (p : BitVec 64) (inside : span.Contains p) : scope.protected p := .inr (held p inside)
  refine ⟨viewMemory_readable grant.toReadable protect, ?_⟩
  intro p inside
  have accessible := grant.writes p inside
  simp only [Memory.canWrite, Memory.allPerm, Bool.and_true] at accessible ⊢
  classical
  simpa [viewMemory_perm, viewPermission, protect p inside, held p inside] using accessible

theorem viewMemory_code {scope : BorrowScope} {memory : Memory} {code : Program}
    (loaded : code.CodeLoaded memory)
    (held : ∀ p, (⟨code.base, code.code.length⟩ : Region).Contains p → scope.protected p) :
    code.CodeLoaded (viewMemory scope memory) := by
  obtain ⟨aligned, valid, bytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, valid, ?_⟩
  intro i fit
  let address := code.base + BitVec.ofNat 64 i
  have inside := caller_region_contains_offset ⟨code.base, code.code.length⟩ valid i fit
  obtain ⟨byte, permission, _⟩ := bytes i fit
  change memory.perm address = some Perm.rx at permission
  refine ⟨byte, ?_, ?_⟩
  · change (viewMemory scope memory).perm address = some Perm.rx
    classical
    rw [viewMemory_perm]
    simp [viewPermission, held address inside, permission, Perm.rx]
  · change (viewMemory scope memory).isLazyFree address = false
    classical
    simp [viewMemory, viewPermission, Memory.isLazyFree, Memory.ofFn, held address inside]

theorem viewMemory_encoded {scope : BorrowScope} {memory : Memory} {base : BitVec 64}
    {value : Crypto.Reference.ByteList} (encoded : EncodedByteList memory base value) :
    EncodedByteList (viewMemory scope memory) base value :=
  ⟨encoded.size, encoded.offset, encoded.count, encoded.bytes⟩

end Discv5.MessageDecrypt.ARM64
