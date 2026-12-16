import ImportedProofs.Discv5PacketEncode.Retained
import ImportedProofs.Discv5PacketEncode.X86_64CipherParent
import ImportedProofs.Discv5PacketEncode.X86_64CipherJump

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}
open EthLibPacket.Networking.Discv5

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

private theorem no_link (w : f.Valid) (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    {a : Address} (outside : ¬f.childLink.Contains a) : offLink s a := by
  intro j hj eq
  have bytes : f.childLink.bytes = 8 := by simp [Frame.childLink,Frame.slot,Frame.linkSize,arch]
  have baseEq : f.childLink.base = s.regs.rsp - 8#64 := by
    rw [w.callee_slots.2.2,sp]
    simp [Frame.childSP,Frame.linkSize,arch]
  apply outside
  rw [eq,← baseEq]
  exact Crypto.ARM64.Imported.caller_region_contains_offset f.childLink
    (w.area_address 1).2.1 j (bytes.symm ▸ hj)

theorem mask_resume {child out : Cpu} (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (fit : (⟨base,extent⟩ : Region).Valid)
    (mapped : ∀ a, (⟨base,extent⟩ : Region).Contains a → text a)
    (loaded : ImageLoaded base calls s.mem)
    (mem : ∀ a, offLink s a → child.mem.read a = s.mem.read a) (sp : s.regs.rsp = f.workingSP)
    (site : MaskSite l f (sitePC base Transfer.ctr.resume) child)
    (ret : CipherReturn (packetScope l f text).protected f.ctr f.masked child out) :
    Cursor base calls Transfer.ctr.resume out ∧ out.regs.rsp = f.workingSP ∧
      Retained l f text 3 s.mem.read out.mem.read := by
  have kept : Retained l f text 3 s.mem.read out.mem.read :=
    (Retained.mask w.stack ret.frame).before_link (fun a h => mem a (no_link w.stack arch sp h))
  refine ⟨⟨ret.live,ret.returns.trans site.link,
    caller_preserved loaded fit (fun a h => kept.shared w a (.inl (mapped a h)))⟩,?_,kept⟩
  change out.regs.get .rsp = _
  rw [ret.stackPointer,site.stack]
  simp [Frame.childSP,Frame.linkSize,arch,BitVec.sub_add_cancel]

theorem seal_resume {child out : Cpu} (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (fit : (⟨base,extent⟩ : Region).Valid)
    (mapped : ∀ a, (⟨base,extent⟩ : Region).Contains a → text a)
    (loaded : ImageLoaded base calls s.mem)
    (mem : ∀ a, offLink s a → child.mem.read a = s.mem.read a) (sp : s.regs.rsp = f.workingSP)
    (site : SealSite l f (sitePC base Transfer.gcm.resume) child)
    (ret : CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out) :
    Cursor base calls Transfer.gcm.resume out ∧ out.regs.rsp = f.workingSP ∧
      Retained l f text 4 s.mem.read out.mem.read := by
  have kept : Retained l f text 4 s.mem.read out.mem.read :=
    (Retained.seal ret.frame).before_link (fun a h => mem a (no_link w.stack arch sp h))
  refine ⟨⟨ret.live,ret.returns.trans site.link,
    caller_preserved loaded fit (fun a h => kept.shared w a (.inl (mapped a h)))⟩,?_,kept⟩
  change out.regs.get .rsp = _
  rw [ret.stackPointer,site.stack]
  simp [Frame.childSP,Frame.linkSize,arch,BitVec.sub_add_cancel]

end Discv5.PacketEncode.X86_64
