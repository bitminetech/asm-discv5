import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay
import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.AES128GCMAE.ARM64
  (Readable Writable keyBuffer ivBuffer inputBuffer aadBuffer outputBuffer callStack entryCapacity)
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def openScope (gcm : BitVec 64) (s : State) (capacity : Nat) : BorrowScope :=
  Crypto.AES128GCMAD.ARM64.scope gcm s 1304 536 capacity

/-- The physical native-call state and real memory grants for the OPEN child.
The permission projection used by the pinned child theorem is derived below. -/
structure OpenEntry (gcm : BitVec 64) (s : State) (packet : ByteArray) (header : Header)
    (key : AES128Key) (capacity : Nat) : Prop where
  matched : MatchingDecode packet header
  pc : s.pc = gcm
  live : s.status = .Running
  images : Crypto.AES128GCMAD.ARM64.CodeLoaded gcm s.mem
  sealedEncoding : EncodedByteList s.mem (inputBuffer s 1304).base (sealedList packet header)
  aadEncoding : EncodedByteList s.mem (aadBuffer s 536).base (associatedList header)
  keyEncoding : ∀ i : Fin 16, s.mem.read8 ((keyBuffer s).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, s.mem.read8 ((ivBuffer s).base + BitVec.ofNat 64 i.val) = header.nonce[i].toBitVec
  keyAccess : Readable s.mem (keyBuffer s)
  ivAccess : Readable s.mem (ivBuffer s)
  sealedAccess : Readable s.mem (inputBuffer s 1304)
  aadAccess : Readable s.mem (aadBuffer s 536)
  outputAccess : Writable s.mem (outputBuffer s capacity)
  stackAccess : Writable s.mem (callStack s)
  headers : 8 ≤ capacity
  capacityField : (entryCapacity s).toNat = capacity
  stackAvailable : 1536 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackOutput : (callStack s).Disjoint (outputBuffer s capacity)
  separate : ∀ p, (openScope gcm s capacity).exclusive p → ¬(openScope gcm s capacity).shared p

theorem image_materialized {m : Memory} {code : Program} (loaded : code.CodeLoaded m)
    (p : BitVec 64) (inside : (⟨code.base, code.code.length⟩ : Region).Contains p) :
    m.isLazyFree p = false := by
  let i := p.toNat - code.base.toNat
  have ge : code.base.toNat ≤ p.toNat := inside.1
  have fit : i < code.code.length := by
    have stop : p.toNat < code.base.toNat + code.code.length := inside.2
    change p.toNat - code.base.toNat < code.code.length
    omega
  have limit := p.isLt
  have small : i < 2^64 := by change p.toNat - code.base.toNat < _; omega
  have address : code.base + BitVec.ofNat 64 i = p := by
    apply BitVec.eq_of_toNat_eq
    have full : code.base.toNat + i = p.toNat := by change _ + (p.toNat - _) = _; omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, full, Nat.mod_eq_of_lt limit]
  rw [← address]
  exact ((codeLoaded_iff.mp loaded).2.2 i fit).2.2

theorem readable_materialized {m : Memory} {region : Region} (readable : Readable m region)
    (p : BitVec 64) (inside : region.Contains p) : m.isLazyFree p = false := by
  have read := readable.bytes p inside
  simp only [Memory.canRead, Memory.allNoLazyFree, Bool.and_true] at read
  have active := (Bool.and_eq_true_iff.mp read).2
  cases value : m.isLazyFree p <;> simp_all

theorem wrapper_span (gcm : BitVec 64) :
    let code := Crypto.AES128GCMAD.ARM64.imageAt gcm .wrapper
    (⟨code.base, code.code.length⟩ : Region) = ⟨gcm, 4 * Crypto.AES128GCMAD.ARM64.instructions.length⟩ := rfl

theorem cipher_span (gcm : BitVec 64) (r : CtrRoutine) :
    let code := Crypto.AES128GCMAD.ARM64.imageAt gcm (.cipher r)
    (⟨code.base, code.code.length⟩ : Region) = ⟨r.address (Crypto.AES128GCMAD.ARM64.aesBase gcm), 4 * r.bytes.length⟩ := by
  cases r <;> rfl

theorem literals_span (gcm : BitVec 64) :
    let code := literalProgram (Crypto.AES128GCMAD.ARM64.aesBase gcm)
    (⟨code.base, code.code.length⟩ : Region) =
      ⟨Crypto.AES128CTR.ARM64.literalAddress (Crypto.AES128GCMAD.ARM64.aesBase gcm), Crypto.AES128CTR.ARM64.literals.size⟩ := rfl

theorem hash_span (gcm : BitVec 64) :
    let code := Crypto.AES128GCMAD.ARM64.imageAt gcm .hash
    (⟨code.base, code.code.length⟩ : Region) = ⟨Crypto.AES128GCMAD.ARM64.hashBase gcm, 212⟩ := rfl

theorem OpenEntry.materialized {gcm s packet header key capacity}
    (entry : OpenEntry gcm s packet header key capacity) (p : BitVec 64)
    (held : (openScope gcm s capacity).protected p) : s.mem.isLazyFree p = false := by
  rcases held with shared | owned
  · rcases shared with keyMem | ivMem | sealedMem | aadMem | image
    · exact readable_materialized entry.keyAccess p keyMem
    · exact readable_materialized entry.ivAccess p ivMem
    · exact readable_materialized entry.sealedAccess p sealedMem
    · exact readable_materialized entry.aadAccess p aadMem
    · rcases image with wrapperCode | ⟨routine, cipher⟩ | literals | hash
      · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .wrapper) entry.images.wrapper p
          ((wrapper_span gcm).symm ▸ wrapperCode)
      · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm (.cipher routine)) (entry.images.aes routine) p
          ((cipher_span gcm routine).symm ▸ cipher)
      · exact image_materialized entry.images.literals p ((literals_span gcm).symm ▸ literals)
      · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .hash) entry.images.hash p
          ((hash_span gcm).symm ▸ hash)
  · rcases owned with stack | output
    · exact readable_materialized entry.stackAccess.toReadable p stack
    · exact readable_materialized entry.outputAccess.toReadable p output

noncomputable def OpenEntry.borrowed {gcm s packet header key capacity}
    (entry : OpenEntry gcm s packet header key capacity) : Crypto.AES128GCMAD.ARM64.Invocation gcm := by
  let scope := openScope gcm s capacity
  let cpu := s.setMem (viewMemory scope s.mem)
  refine {
    cpu := cpu
    sealedExtent := 1304
    aadExtent := 536
    outputExtent := capacity
    key := key
    iv := header.nonce
    sealed := sealedList packet header
    associated := associatedList header
    pc := entry.pc
    live := entry.live
    images := ?_
    sealedLayout := entry.matched.layouts.2
    aadLayout := entry.matched.layouts.1
    sealedSize := Nat.le_refl 1304
    aadSize := Nat.le_refl 536
    sealedEncoding := viewMemory_encoded entry.sealedEncoding
    aadEncoding := viewMemory_encoded entry.aadEncoding
    keyEncoding := entry.keyEncoding
    ivEncoding := entry.ivEncoding
    keyAccess := viewMemory_readable entry.keyAccess (fun _ h => .inl (.inl h))
    ivAccess := viewMemory_readable entry.ivAccess (fun _ h => .inl (.inr (.inl h)))
    sealedAccess := viewMemory_readable entry.sealedAccess (fun _ h => .inl (.inr (.inr (.inl h))))
    aadAccess := viewMemory_readable entry.aadAccess (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    outputAccess := viewMemory_writable entry.outputAccess (fun _ h => .inr h)
    stackAccess := viewMemory_writable entry.stackAccess (fun _ h => .inl h)
    headers := entry.headers
    capacity := entry.capacityField
    stackAvailable := entry.stackAvailable
    stackAligned := entry.stackAligned
    linkAligned := entry.linkAligned
    stackOutput := entry.stackOutput
    separate := entry.separate
    permissions := viewMemory_scoped scope s.mem }
  have executable (p : BitVec 64) (h : Crypto.AES128GCMAD.ARM64.executable gcm p) :
      scope.protected p := .inl (.inr (.inr (.inr (.inr h))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .wrapper) entry.images.wrapper
      (fun p h => executable p (.inl ((wrapper_span gcm) ▸ h)))
  · intro r
    exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm (.cipher r)) (entry.images.aes r)
      (fun p h => executable p (.inr (.inl ⟨r, (cipher_span gcm r) ▸ h⟩)))
  · exact viewMemory_code entry.images.literals
      (fun p h => executable p (.inr (.inr (.inl ((literals_span gcm) ▸ h)))))
  · exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .hash) entry.images.hash
      (fun p h => executable p (.inr (.inr (.inr ((hash_span gcm) ▸ h)))))

theorem OpenEntry.refines {gcm s packet header key capacity}
    (entry : OpenEntry gcm s packet header key capacity) :
    PermissionRefines entry.borrowed.scope.protected entry.borrowed.cpu.mem s.mem :=
  viewMemory_refines _ _ entry.materialized

theorem OpenEntry.reference {gcm s packet header key capacity}
    (entry : OpenEntry gcm s packet header key capacity) :
    entry.borrowed.reference = gcmAD key header.nonce (sealedList packet header) (associatedList header) capacity := by
  change gcmAD _ _ _ _ (entryCapacity s).toNat = _
  rw [entry.capacityField]
  rfl

end Discv5.MessageDecrypt.ARM64
