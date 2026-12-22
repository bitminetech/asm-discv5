import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentEntryMemory

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Reference (AES128Key ByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.AES128GCMAD.RISCV64 (ivBuffer aadBuffer inputBuffer outputBuffer callStack
  constantRegion aesBase hashBase cipherRegion hashRegion wrapperRegion instructions)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literalAddress)
open Crypto.Keccak256 (byteLength)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem gcm_reached {linked : LinkedImage} {s cpu : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (regs : OpenRegisters linked s cpu)
    (sealed : EncodedByteList cpu.mem (sealedBuffer s).base (sealedList packet.bytes header))
    (perms : SamePermission s cpu) (eager : ∀ p, cpu.mem.isLazyFree p = false)
    (frame : ∀ p, ¬(wrapperStack s).Contains p → cpu.mem.read8 p = s.mem.read8 p) :
    GCMReached linked cpu packet header key capacity := by
  obtain ⟨k, n, i, a, o, st⟩ := open_register_regions (capacity := capacity) regs
  obtain ⟨wFit, hFit, cFit⟩ := gcm_scope_fits linked
  let b := gcmBase linked
  have code (p : Addr) (hit : gcmCode b p) : cpu.mem.read8 p = s.mem.read8 p :=
    frame p (fun h => entry.exclusive p (.inl h) (.inr (.inr (.inr (.inr (.inr hit))))))
  have hdr (p : Addr) (hit : (headerBuffer s).Contains p) : cpu.mem.read8 p = s.mem.read8 p :=
    frame p (fun h => entry.exclusive p (.inl h) (.inl hit))
  have keyByte (p : Addr) (hit : (keyBuffer s).Contains p) : cpu.mem.read8 p = s.mem.read8 p :=
    frame p (fun h => entry.exclusive p (.inl h) (.inr (.inl hit)))
  have aadFit : 528 + 536 ≤ (headerBuffer s).bytes := by change 528 + 536 ≤ 1064; decide
  have nonceFit : 16 + 12 ≤ (headerBuffer s).bytes := by change 16 + 12 ≤ 1064; decide
  have nonceAccess := readable_slice entry.headerAccess 16 12 nonceFit
  have aadAccess := readable_slice entry.headerAccess 528 536 aadFit
  have size (m : Nat) : cpu.mem.canExec b m = s.mem.canExec b m :=
    (allPerm_eq_of_perm perms (·.x) b m).symm
  refine {
    wrapperCode := ?_
    hashCode := ?_
    cipherCode := ?_
    constants := ?_
    wrapperExec := (size _).trans entry.gcmExec
    hashExec := (allPerm_eq_of_perm perms (·.x) _ _).symm.trans entry.hashExec
    cipherExec := fun r => (allPerm_eq_of_perm perms (·.x) _ _).symm.trans (entry.cipherExec r)
    key := ?_
    nonce := ?_
    sealed := i ▸ sealed
    aad := ?_
    capacityValue := ?_
    keyAccess := k ▸ eager_readable perms eager entry.keyAccess
    nonceAccess := n ▸ eager_readable perms eager nonceAccess
    sealedAccess := i ▸ eager_readable perms eager
      (readable_slice entry.stackAccess.toReadable 1712 1304 (by change 1712 + 1304 ≤ 3024; decide))
    aadAccess := a ▸ eager_readable perms eager aadAccess
    outputAccess := o ▸ eager_writable perms eager entry.messageAccess
    stackAccess := st ▸ eager_writable perms eager
      (writable_slice entry.stackAccess 0 1600 (by change 0 + 1600 ≤ 3024; decide))
    constantAligned := entry.constantAligned
    constantAccess := eager_readable perms eager entry.constantAccess }
  · intro j hit
    have point := caller_region_contains_offset _ wFit j (by change j < byteLength instructions + 2; omega)
    have h := code _ (.inl point)
    exact (congrArg UInt8.ofBitVec h).trans (entry.gcmLoaded j hit)
  · intro j hit
    have point := caller_region_contains_offset _ hFit j (by change j < byteLength AES128GHASH.RV64.imageBytes + 2; omega)
    have h := code _ (.inr (.inl point))
    exact (congrArg UInt8.ofBitVec h).trans (entry.hashLoaded j hit)
  · refine ⟨?_, ?_⟩
    · intro r j hit
      have point := caller_region_contains_offset _ (cFit r) j (by change j < byteLength r.bytes + 2; omega)
      have h := code _ (.inr (.inr (.inr ⟨r, point⟩)))
      exact (congrArg UInt8.ofBitVec h).trans (entry.cipherLoaded.bytes r j hit)
    · intro r j hit
      rw [← perms]
      exact entry.cipherLoaded.readOnly r j hit
  · refine ⟨?_, ?_⟩
    · intro j
      have point : (constantRegion (aesBase b)).Contains (literalAddress (aesBase b) j) := by
        simpa [constantRegion, literalAddress] using
          (caller_region_contains_offset _ entry.constantAccess.valid j.val j.isLt)
      exact (code _ (.inr (.inr (.inl point)))).trans (entry.literalsLoaded.bytes j)
    · intro j
      rw [← perms]
      exact entry.literalsLoaded.immutable j
  · intro j
    rw [k]
    exact (keyByte _ (caller_region_contains_offset _ entry.keyAccess.valid j.val j.isLt)).trans
      (entry.keyEncoding j)
  · intro j
    rw [n]
    have atSlice := caller_region_contains_offset _ nonceAccess.valid j.val j.isLt
    have inside := Crypto.HMACSHA256.regionSlice_inside _ 16 12 entry.headerAccess.valid nonceFit _ atSlice
    exact (hdr _ inside).trans (entry.nonceEncoding j)
  · rw [a]
    exact encoded_from_bytes entry.aadEncoding entry.matched.layouts.1
      (by change 536 ≤ 536; decide) aadAccess.valid
      (fun p h => hdr p (Crypto.HMACSHA256.regionSlice_inside _ 528 536 entry.headerAccess.valid aadFit p h))
  · have address : cpu.reg 14#5 = (messageBuffer s capacity).base := congrArg Crypto.Baseline.Region.base o
    unfold wrapperOutputCapacity
    rw [address, word_from_bytes _ (fun j hj => ?_)]
    · exact entry.capacityField
    · have bound := entry.readableSizeField
      have inside := caller_region_contains_offset _ entry.messageAccess.valid j (by change j < capacity; omega)
      exact frame _ (fun h => entry.stackMessage _ ⟨h, inside⟩)

#print axioms gcm_reached
end Discv5.MessageDecrypt.RISCV64
