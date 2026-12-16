import ImportedProofs.Discv5PacketEncode.Retained
import ImportedProofs.Discv5PacketEncode.RISCV64CipherParent
import ImportedProofs.Discv5PacketEncode.RISCV64CipherJump

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}
open EthLibPacket.Networking.Discv5

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

private theorem code_kept {m n : Machine} (loaded : ImageMapped (view p m) base (image linked))
    (fit : (callerCode base).Valid)
    (code : ∀ a, (callerCode base).Contains a → (view p n).byteAt a = (view p m).byteAt a) :
    ImageMapped (view p n) base (image linked) := by
  intro j hj
  rw [code]
  · exact loaded j hj
  · apply offset_in_region fit
    rw [image_extent] at hj
    change j < 534 at hj
    change j < 536
    omega

theorem mask_resume {child out : Machine} (w : Workspace l f i text)
    (fit : (callerCode base).Valid)
    (mapped : ∀ a, (callerCode base).Contains a → text a)
    (loaded : ImageMapped (view p s) base (image linked))
    (mem : child.mem = s.mem) (sp : child.regs.get? .x2 = some f.workingSP)
    (ret : CipherExit p (packetScope l f text).protected f.ctr f.masked (sitePC linked base Transfer.ctr.resume) child out) :
    out.regs.get? .PC = some (sitePC linked base Transfer.ctr.resume) ∧ out.regs.get? .x2 = some f.workingSP ∧
      ImageMapped (view p out) base (image linked) ∧
      Retained l f text 3 (view p s).byteAt (view p out).byteAt := by
  have cells (a) : (view p child).byteAt a = (view p s).byteAt a := by
    unfold view
    simp only [mem]
  have kept : Retained l f text 3 (view p s).byteAt (view p out).byteAt :=
    (Retained.mask w.stack ret.frame).before_link (fun q _ => cells q)
  exact ⟨ret.returns,ret.stackPointer.trans sp,code_kept loaded fit
    (fun a h => kept.shared w a (.inl (mapped a h))),kept⟩

theorem seal_resume {child out : Machine} (w : Workspace l f i text)
    (fit : (callerCode base).Valid)
    (mapped : ∀ a, (callerCode base).Contains a → text a)
    (loaded : ImageMapped (view p s) base (image linked))
    (mem : child.mem = s.mem) (sp : child.regs.get? .x2 = some f.workingSP)
    (ret : CipherExit p (packetScope l f text).protected f.gcm f.ciphertext (sitePC linked base Transfer.gcm.resume) child out) :
    out.regs.get? .PC = some (sitePC linked base Transfer.gcm.resume) ∧ out.regs.get? .x2 = some f.workingSP ∧
      ImageMapped (view p out) base (image linked) ∧
      Retained l f text 4 (view p s).byteAt (view p out).byteAt := by
  have cells (a) : (view p child).byteAt a = (view p s).byteAt a := by
    unfold view
    simp only [mem]
  have kept : Retained l f text 4 (view p s).byteAt (view p out).byteAt :=
    (Retained.seal ret.frame).before_link (fun q _ => cells q)
  exact ⟨ret.returns,ret.stackPointer.trans sp,code_kept loaded fit
    (fun a h => kept.shared w a (.inl (mapped a h))),kept⟩

end Discv5.PacketEncode.RISCV64
