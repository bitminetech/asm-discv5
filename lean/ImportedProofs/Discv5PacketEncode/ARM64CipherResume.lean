import ImportedProofs.Discv5PacketEncode.Retained
import ImportedProofs.Discv5PacketEncode.ARM64CipherParent
import ImportedProofs.Discv5PacketEncode.ARM64CipherJump

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}
open EthLibPacket.Networking.Discv5

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open Crypto.ARM64.Imported (allPerm_true_iff)

private theorem code_kept {m n : Memory} (loaded : ImageLoaded base calls m)
    (fit : Region.Valid ⟨base,624⟩)
    (code : ∀ a, Region.Contains ⟨base,624⟩ a → n.cells a = m.cells a) :
    ImageLoaded base calls n := by
  intro i
  obtain ⟨align,exec,encoded⟩ := loaded i
  have cells (j : Nat) (hj : j < 4) : n.cells (sitePC base i + BitVec.ofNat 64 j) =
      m.cells (sitePC base i + BitVec.ofNat 64 j) := by
    apply code
    have bound : 4 * i.val + j < 624 := by have := i.isLt; omega
    have inside := offset_in fit (i := 4 * i.val + j) bound
    change (⟨base,624⟩ : Region).Contains (base + BitVec.ofNat 64 (4 * i.val + j)) at inside
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at inside
  refine ⟨align,?_,(read32_agrees (before := m) cells).trans encoded⟩
  rw [Memory.canExec,allPerm_true_iff] at exec ⊢
  intro j hj
  have same : n.perm (sitePC base i + BitVec.ofNat 64 j) = m.perm (sitePC base i + BitVec.ofNat 64 j) := by
    unfold Memory.perm
    rw [cells j hj]
  rw [same]
  exact exec j hj

theorem mask_resume {child out : State} (w : Workspace l f i text)
    (arch : f.isa = .arm64) (fit : (⟨base,624⟩ : Region).Valid)
    (mapped : ∀ a, (⟨base,624⟩ : Region).Contains a → text a)
    (loaded : ImageLoaded base calls s.mem)
    (mem : child.mem = s.mem)
    (site : MaskSite l f (sitePC base Transfer.ctr.resume) child)
    (ret : CipherReturn (packetScope l f text).protected f.ctr f.masked child out) :
    Cursor base calls Transfer.ctr.resume out ∧ out.sp = f.workingSP ∧
      Retained l f text 3 s.mem.cells out.mem.cells := by
  have kept : Retained l f text 3 s.mem.cells out.mem.cells :=
    (Retained.mask w.stack ret.frame).before_link (by rw [mem]; intros; rfl)
  refine ⟨⟨ret.abi.running,ret.abi.pc.trans site.link,
    code_kept loaded fit (fun a h => kept.shared w a (.inl (mapped a h)))⟩,?_,kept⟩
  rw [ret.abi.stack,site.stack]
  simp [Frame.childSP,Frame.linkSize,arch]

theorem seal_resume {child out : State} (w : Workspace l f i text)
    (arch : f.isa = .arm64) (fit : (⟨base,624⟩ : Region).Valid)
    (mapped : ∀ a, (⟨base,624⟩ : Region).Contains a → text a)
    (loaded : ImageLoaded base calls s.mem)
    (mem : child.mem = s.mem)
    (site : SealSite l f (sitePC base Transfer.gcm.resume) child)
    (ret : CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out) :
    Cursor base calls Transfer.gcm.resume out ∧ out.sp = f.workingSP ∧
      Retained l f text 4 s.mem.cells out.mem.cells := by
  have kept : Retained l f text 4 s.mem.cells out.mem.cells :=
    (Retained.seal ret.frame).before_link (by rw [mem]; intros; rfl)
  refine ⟨⟨ret.abi.running,ret.abi.pc.trans site.link,
    code_kept loaded fit (fun a h => kept.shared w a (.inl (mapped a h)))⟩,?_,kept⟩
  rw [ret.abi.stack,site.stack]
  simp [Frame.childSP,Frame.linkSize,arch]

end Discv5.PacketEncode.ARM64
