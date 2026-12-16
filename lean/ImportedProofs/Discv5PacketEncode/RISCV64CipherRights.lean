import ImportedProofs.Discv5PacketEncode.RISCV64SealRegions
import ImportedProofs.Discv5PacketEncode.Access

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline

open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 28000
set_option maxHeartbeats 2500000

theorem narrow_scoped (scope : BorrowScope) (m : Arm64.Memory) :
    ScopedPermissions scope (viewMemory scope m) :=
  let h := view_permissions scope m
  ⟨h.1,h.2.1,h.2.2⟩

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {image : Address → Prop}
    {link : Address} {s : Crypto.RISCV64.CPU}

section
open Crypto.AES128CTR.RISCV64

theorem mask_grants (base : Address) (site : MaskSite l f link s)
    (w : Workspace l f i image) (arch : f.isa = .riscv64)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)) :
    MaskGrants (viewMemory (wrapperScope base s 520 520) s.mem) l f := by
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
  · exact fun p h => view_read (.inr (owns p h)) (rights.readable p (.inr (.inl (w.stack.ctr_area.2 p h))))
  · exact fun p h => view_write (owns p h) (rights.writable p (.inl (w.stack.ctr_area.2 p h)))
  · exact fun p h => view_read (read0 p h) (rights.readable p (.inl (.inr (.inl (keyIn.2 p h)))))
  · exact fun p h => view_read (read1 p h) (rights.readable p (.inr (.inr (.inl (ivIn.2 p h)))))
  · exact fun p h => view_read (read2 p h) (rights.readable p (.inr (.inl ((w.stack.area_address 2).2.2 p h))))
  · exact fun p h => view_read (.inr (writes p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 3).2.2 p h))))
  · exact fun p h => view_write (writes p h) (rights.writable p (.inl ((w.stack.area_address 3).2.2 p h)))

end

section
open Crypto.AES128GCMAE.RISCV64

theorem seal_grants (base : Address) (site : SealSite l f link s)
    (w : Workspace l f i image) (arch : f.isa = .riscv64)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)) :
    SealGrants (viewMemory (callScope base s l.message.bytes 536 1304) s.mem) l f := by
  obtain ⟨_,nonceIn,aadIn,_⟩ := w.valid.cipher_regions
  obtain ⟨key,iv,msg,aad,cipher,stack⟩ := site.regions w.stack arch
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
  constructor
  · exact fun p h => view_read (read0 p h) (rights.readable p (.inl (.inr (.inr (.inl h)))))
  · exact fun p h => view_read (read1 p h) (rights.readable p (.inr (.inr (.inl (nonceIn.2 p h)))))
  · exact fun p h => view_read (read2 p h) (rights.readable p (.inl (.inr (.inr (.inr h)))))
  · exact fun p h => view_read (read3 p h) (rights.readable p (.inr (.inr (.inl (aadIn.2 p h)))))
  · exact fun p h => view_read (.inr (writes p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 4).2.2 p h))))
  · exact fun p h => view_write (writes p h) (rights.writable p (.inl ((w.stack.area_address 4).2.2 p h)))
  · exact fun p h => view_read (.inr (owns p h)) (rights.readable p (.inr (.inl ((w.stack.area_address 0).2.2 p h))))
  · exact fun p h => view_write (owns p h) (rights.writable p (.inl ((w.stack.area_address 0).2.2 p h)))

end

end Discv5.PacketEncode.RISCV64
