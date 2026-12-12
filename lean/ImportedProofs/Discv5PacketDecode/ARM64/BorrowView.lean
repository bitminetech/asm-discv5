import ImportedProofs.Discv5PacketDecode.ARM64.Complete
import ImportedProofs.Discv5MessageDecrypt.ARM64.Project

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (literalProgram)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.MessageDecrypt.ARM64 (image_materialized readable_materialized viewMemory
  viewMemory_code viewMemory_encoded viewMemory_readable viewMemory_refines viewMemory_scoped
  viewMemory_writable)
open Discv5.SendWhoareyou.ARM64 (literalSize)

set_option maxRecDepth 12000

private theorem literalSpan (ctr : Addr) :
    (⟨(literalProgram ctr).base, (literalProgram ctr).code.length⟩ : Region) = literalRegion ctr := by
  change (⟨_, (literalProgram ctr).code.length⟩ : Region) = ⟨_, _⟩
  rw [literalSize]
  rfl

theorem Entry.materialized {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) (p : Addr)
    (held : (scope base copy ctr loadBE s packet.size).protected p) : s.mem.isLazyFree p = false := by
  rcases held with shared | owned
  · rcases shared with input | node | format | literal | images
    · exact readable_materialized ⟨entry.packetAccess.valid, entry.packetAccess.bytes⟩ p input
    · exact readable_materialized ⟨entry.nodeIdAccess.valid, entry.nodeIdAccess.bytes⟩ p node
    · exact readable_materialized ⟨entry.formatAccess.valid, entry.formatAccess.bytes⟩ p format
    · exact image_materialized (code := literalProgram ctr) entry.ctrLiterals p ((literalSpan ctr).symm ▸ literal)
    · rcases images with wrapper | copyImage | be | ⟨r, cipher⟩
      · exact image_materialized entry.wrapperImage p wrapper
      · exact image_materialized entry.copyImage p copyImage
      · exact image_materialized entry.loadBEImage p be
      · exact image_materialized (entry.ctrImage r) p cipher
  · rcases owned with output | stack
    · exact readable_materialized ⟨entry.headerAccess.valid, entry.headerAccess.bytes⟩ p output
    · exact readable_materialized ⟨entry.stackAccess.valid, entry.stackAccess.bytes⟩ p stack

noncomputable def projected (base copy ctr loadBE : Addr) (s : State) (extent : Nat) : State :=
  s.setMem (viewMemory (scope base copy ctr loadBE s extent) s.mem)

theorem projected_scoped (base copy ctr loadBE : Addr) (s : State) (extent : Nat) :
    ScopedPermissions (scope base copy ctr loadBE s extent)
      (projected base copy ctr loadBE s extent).mem :=
  viewMemory_scoped _ _

theorem Entry.refines {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) :
    PermissionRefines (scope base copy ctr loadBE s packet.size).protected
      (projected base copy ctr loadBE s packet.size).mem s.mem :=
  viewMemory_refines _ _ entry.materialized

theorem Entry.project {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) :
    Entry base copy ctr loadBE calls (projected base copy ctr loadBE s packet.size) packet nodeId := by
  let borrow := scope base copy ctr loadBE s packet.size
  have image (p : Addr) (h : executable base copy ctr loadBE p) : borrow.protected p :=
    .inl (.inr (.inr (.inr (.inr h))))
  have readable {region : Region} (grant : Readable s.mem region)
      (held : ∀ p, region.Contains p → borrow.protected p) :
      Readable (viewMemory borrow s.mem) region := by
    have derived := viewMemory_readable ⟨grant.valid, grant.bytes⟩ held
    exact ⟨derived.valid, derived.bytes⟩
  have writable {region : Region} (grant : Writable s.mem region)
      (held : ∀ p, region.Contains p → borrow.exclusive p) :
      Writable (viewMemory borrow s.mem) region := by
    have derived := viewMemory_writable ⟨⟨grant.valid, grant.bytes⟩, grant.writes⟩ held
    exact ⟨⟨derived.valid, derived.bytes⟩, derived.writes⟩
  exact {
    pc := entry.pc
    live := entry.live
    relocations := entry.relocations
    wrapperImage := viewMemory_code entry.wrapperImage (fun p h => image p (.inl h))
    copyImage := viewMemory_code entry.copyImage (fun p h => image p (.inr (.inl h)))
    loadBEImage := viewMemory_code entry.loadBEImage (fun p h => image p (.inr (.inr (.inl h))))
    ctrPlacement := entry.ctrPlacement
    ctrImage := fun r => viewMemory_code (entry.ctrImage r) (fun p h => image p (.inr (.inr (.inr ⟨r, h⟩))))
    ctrLiterals := viewMemory_code (code := literalProgram ctr) entry.ctrLiterals
      (fun _ h => .inl (.inr (.inr (.inr (.inl (literalSpan ctr ▸ h))))))
    format := entry.format
    formatAccess := readable entry.formatAccess (fun _ h => .inl (.inr (.inr (.inl h))))
    stackAvailable := entry.stackAvailable
    stackAligned := entry.stackAligned
    argumentAligned := entry.argumentAligned
    linkAligned := entry.linkAligned
    linkOutside := entry.linkOutside
    packetSize := entry.packetSize
    packetLayout := entry.packetLayout
    packetAccess := readable entry.packetAccess (fun _ h => .inl (.inl h))
    packetEncoding := viewMemory_encoded entry.packetEncoding
    nodeIdAccess := readable entry.nodeIdAccess (fun _ h => .inl (.inr (.inl h)))
    nodeIdEncoding := entry.nodeIdEncoding
    headerAccess := writable entry.headerAccess (fun _ h => .inl h)
    stackAccess := writable entry.stackAccess (fun _ h => .inr h)
    exclusive := entry.exclusive
    headerStack := entry.headerStack }

end Discv5.PacketDecode.ARM64
