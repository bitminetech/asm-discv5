import ImportedProofs.Discv5PacketEncode.X86_64SealRegions
import ImportedProofs.Discv5PacketEncode.Access

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxRecDepth 28000
set_option maxHeartbeats 2500000

def narrow (scope : BorrowScope) (auth : Authority) : Authority where
  readable p := auth.readable p ∧ scope.protected p
  writable p := auth.writable p ∧ scope.exclusive p
  executable p := auth.executable p ∧ scope.protected p

theorem narrow_scoped (scope : BorrowScope) (auth : Authority) :
    ScopedAuthority scope (narrow scope auth) :=
  ⟨fun _ h => h.2,fun _ h => h.2,fun _ h => h.2⟩

theorem narrow_read {scope : BorrowScope} {auth : Authority} {p : Address}
    (on : scope.protected p) (h : Readable auth p) : Readable (narrow scope auth) p :=
  ⟨h.1,h.2,on⟩

theorem narrow_write {scope : BorrowScope} {auth : Authority} {p : Address}
    (on : scope.exclusive p) (h : Writable auth p) : Writable (narrow scope auth) p :=
  ⟨h.1,h.2,on⟩

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {image : Address → Prop}
    {link : Address} {s : X86.Cpu} {auth : Authority}

section
open Crypto.AES128CTR.X86_64

theorem mask_grants (base : Address) (site : MaskSite l f link s)
    (w : Workspace l f i image) (arch : f.isa = .x86_64)
    (rights : DataRights l f (Readable auth) (Writable auth)) :
    MaskGrants (narrow (wrapperScope base s 520 520) auth) l f := by
  obtain ⟨ivIn,_,_,keyIn⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,plain,masked,stack⟩ := site.regions w.stack arch
  let loan := wrapperScope base s 520 520
  have owns (p) (h : f.ctr.Contains p) : loan.exclusive p := .inl (stack.symm ▸ h)
  have writes (p) (h : f.masked.Contains p) : loan.exclusive p := .inr (masked.symm ▸ h)
  have read0 (p) (h : l.maskingBlock.Contains p) : loan.protected p :=
    .inl (.inl (key.symm ▸ h))
  have read1 (p) (h : l.counterBlock.Contains p) : loan.protected p :=
    .inl (.inr (.inl (iv.symm ▸ h)))
  have read2 (p) (h : f.plain.Contains p) : loan.protected p :=
    .inl (.inr (.inr (.inl (plain.symm ▸ h))))
  constructor
  · exact fun p h => narrow_read (.inr (owns p h)) (rights.readable p (.inr (.inl (w.stack.ctr_area.2 p h))))
  · exact fun p h => narrow_write (owns p h) (rights.writable p (.inl (w.stack.ctr_area.2 p h)))
  · exact fun p h => narrow_read (read0 p h) (rights.readable p (.inl (.inr (.inl (keyIn.2 p h)))))
  · exact fun p h => narrow_read (read1 p h) (rights.readable p (.inr (.inr (.inl (ivIn.2 p h)))))
  · exact fun p h => narrow_read (read2 p h) (rights.readable p (.inr (.inl ((w.stack.area_address 2).2.2 p h))))
  · exact fun p h => narrow_read (.inr (writes p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 3).2.2 p h))))
  · exact fun p h => narrow_write (writes p h) (rights.writable p (.inl ((w.stack.area_address 3).2.2 p h)))

end

section
open Crypto.AES128GCMAE.X86_64

theorem seal_grants (base : Address) (site : SealSite l f link s)
    (w : Workspace l f i image) (arch : f.isa = .x86_64)
    (rights : DataRights l f (Readable auth) (Writable auth)) :
    SealGrants (narrow (callScope base s l.message.bytes 536 1304) auth) l f := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack,slot⟩ := site.regions w.stack arch
  let loan := callScope base s l.message.bytes 536 1304
  have owns (p) (h : f.gcm.Contains p) : loan.exclusive p := .inl (stack.symm ▸ h)
  have writes (p) (h : f.ciphertext.Contains p) : loan.exclusive p := .inr (cipher.symm ▸ h)
  have read0 (p) (h : l.secret.Contains p) : loan.protected p :=
    .inl (.inl (key.symm ▸ h))
  have read1 (p) (h : l.nonceBlock.Contains p) : loan.protected p :=
    .inl (.inr (.inl (iv.symm ▸ h)))
  have read2 (p) (h : l.message.Contains p) : loan.protected p :=
    .inl (.inr (.inr (.inl (msg.symm ▸ h))))
  have read3 (p) (h : l.output.Contains p) : loan.protected p :=
    .inl (.inr (.inr (.inr (.inl (aad.symm ▸ h)))))
  have read4 (p) (h : f.childLink.Contains p) : loan.protected p :=
    .inl (.inr (.inr (.inr (.inr (.inl (slot.symm ▸ h))))))
  constructor
  · exact fun p h => narrow_read (read0 p h) (rights.readable p (.inl (.inr (.inr (.inl h)))))
  · exact fun p h => narrow_read (read1 p h) (rights.readable p (.inr (.inr (.inl (nonceIn.2 p h)))))
  · exact fun p h => narrow_read (read2 p h) (rights.readable p (.inl (.inr (.inr (.inr h)))))
  · exact fun p h => narrow_read (read3 p h) (rights.readable p (.inr (.inr (.inl (aadIn.2 p h)))))
  · exact fun p h => narrow_read (read4 p h) (rights.readable p (.inr (.inl ((w.stack.area_address 1).2.2 p h))))
  · exact fun p h => narrow_read (.inr (writes p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 4).2.2 p h))))
  · exact fun p h => narrow_write (writes p h) (rights.writable p (.inl ((w.stack.area_address 4).2.2 p h)))
  · exact fun p h => narrow_read (.inr (owns p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 0).2.2 p h))))
  · exact fun p h => narrow_write (owns p h) (rights.writable p (.inl ((w.stack.area_address 0).2.2 p h)))

end

end Discv5.PacketEncode.X86_64
