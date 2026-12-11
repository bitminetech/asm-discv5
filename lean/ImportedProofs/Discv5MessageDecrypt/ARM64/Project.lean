import ImportedProofs.Discv5MessageDecrypt.ARM64.Layout

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Region BorrowScope)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.AES128CTR.ARM64 (literalProgram)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem wrapper_region (base : BitVec 64) (calls : CallWords) :
    (⟨(program base calls).base, (program base calls).code.length⟩ : Region) = ⟨base, 200⟩ := rfl

private theorem copy_region (copy : BitVec 64) :
    let code := Discv5.Copy.ARM64.program copy
    (⟨code.base, code.code.length⟩ : Region) = ⟨copy, 48⟩ := rfl

theorem Entry.materialized {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) (p : BitVec 64)
    (held : (parentScope base copy gcm s packet.size capacity).protected p) : s.mem.isLazyFree p = false := by
  rcases held with shared | owned
  · rcases shared with headerMem | keyMem | packetMem | images
    · exact readable_materialized entry.headerAccess p headerMem
    · exact readable_materialized entry.keyAccess p keyMem
    · exact readable_materialized entry.packetAccess p packetMem
    · rcases images with wrapperCode | copyCode | gcmCode
      · exact image_materialized entry.wrapperImage p ((wrapper_region base calls).symm ▸ wrapperCode)
      · exact image_materialized entry.copyProgram p ((copy_region copy).symm ▸ copyCode)
      · rcases gcmCode with wrapperCode | ⟨routine, cipher⟩ | literals | hash
        · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .wrapper)
            entry.openImages.wrapper p ((wrapper_span gcm).symm ▸ wrapperCode)
        · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm (.cipher routine))
            (entry.openImages.aes routine) p ((cipher_span gcm routine).symm ▸ cipher)
        · exact image_materialized entry.openImages.literals p ((literals_span gcm).symm ▸ literals)
        · exact image_materialized (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .hash)
            entry.openImages.hash p ((hash_span gcm).symm ▸ hash)
  · rcases owned with stack | output
    · exact readable_materialized entry.stackAccess.toReadable p stack
    · exact readable_materialized entry.messageAccess.toReadable p output

noncomputable def projected (base copy gcm : BitVec 64) (s : State)
    (packetSize capacity : Nat) : State :=
  s.setMem (viewMemory (parentScope base copy gcm s packetSize capacity) s.mem)

theorem Entry.refines {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    PermissionRefines (parentScope base copy gcm s packet.size capacity).protected
      (projected base copy gcm s packet.size capacity).mem s.mem :=
  viewMemory_refines _ _ entry.materialized

theorem projection_projected (base copy gcm : BitVec 64) (s : State) (packetSize capacity : Nat) :
    CPUProjection (projected base copy gcm s packetSize capacity) = CPUProjection s := by
  cases s
  rfl

theorem projected_scoped (base copy gcm : BitVec 64) (s : State) (packetSize capacity : Nat) :
    ScopedPermissions (parentScope base copy gcm s packetSize capacity)
      (projected base copy gcm s packetSize capacity).mem :=
  viewMemory_scoped _ _

theorem Entry.project {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    Entry base copy gcm calls (projected base copy gcm s packet.size capacity) packet header key capacity := by
  let scope := parentScope base copy gcm s packet.size capacity
  have code (p : BitVec 64) (h : parentCode base copy gcm p) : scope.protected p :=
    .inl (.inr (.inr (.inr h)))
  have gcmCode (p : BitVec 64) (h : Crypto.AES128GCMAD.ARM64.executable gcm p) : scope.protected p :=
    code p (.inr (.inr h))
  refine {
    pc := entry.pc
    live := entry.live
    relocations := entry.relocations
    wrapperImage := viewMemory_code entry.wrapperImage (fun p h => code p (.inl ((wrapper_region base calls) ▸ h)))
    copyProgram := viewMemory_code entry.copyProgram (fun p h => code p (.inr (.inl ((copy_region copy) ▸ h))))
    copyValid := entry.copyValid
    copyWrapper := entry.copyWrapper
    copyImage := ?_
    openImages := ?_
    matched := entry.matched
    packetLayout := entry.packetLayout
    packetEncoding := viewMemory_encoded entry.packetEncoding
    aadEncoding := viewMemory_encoded entry.aadEncoding
    keyEncoding := entry.keyEncoding
    nonceEncoding := entry.nonceEncoding
    headerAccess := viewMemory_readable entry.headerAccess (fun _ h => .inl (.inl h))
    keyAccess := viewMemory_readable entry.keyAccess (fun _ h => .inl (.inr (.inl h)))
    packetAccess := viewMemory_readable entry.packetAccess (fun _ h => .inl (.inr (.inr (.inl h))))
    messageAccess := viewMemory_writable entry.messageAccess (fun _ h => .inr h)
    stackAccess := viewMemory_writable entry.stackAccess (fun _ h => .inl h)
    capacityField := entry.capacityField
    readableSizeField := entry.readableSizeField
    aligned := entry.aligned
    stackAvailable := entry.stackAvailable
    stackAligned := entry.stackAligned
    linkAligned := entry.linkAligned
    stackMessage := entry.stackMessage
    exclusive := entry.exclusive }
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.copyImage i
    refine ⟨aligned, ?_, word⟩
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j fit
    have allowed := (allPerm_true_iff _ (·.x) _ _).mp executable j fit
    let p := copy + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j
    have guarded := caller_region_contains_offset ⟨copy, 48⟩ entry.copyValid (4 * i.val + j)
      (by change 4 * i.val + j < 48; have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at guarded
    have held := code p (.inr (.inl guarded))
    change ((viewMemory scope s.mem).perm p).x = true
    classical
    simpa [viewMemory_perm, viewPermission, held] using allowed
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .wrapper) entry.openImages.wrapper
        (fun p h => gcmCode p (.inl ((wrapper_span gcm) ▸ h)))
    · intro r
      exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm (.cipher r)) (entry.openImages.aes r)
        (fun p h => gcmCode p (.inr (.inl ⟨r, (cipher_span gcm r) ▸ h⟩)))
    · exact viewMemory_code (code := literalProgram (Crypto.AES128GCMAD.ARM64.aesBase gcm)) entry.openImages.literals
        (fun p h => gcmCode p (.inr (.inr (.inl ((literals_span gcm) ▸ h)))))
    · exact viewMemory_code (code := Crypto.AES128GCMAD.ARM64.imageAt gcm .hash) entry.openImages.hash
        (fun p h => gcmCode p (.inr (.inr (.inr ((hash_span gcm) ▸ h)))))

end Discv5.MessageDecrypt.ARM64
