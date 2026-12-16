import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep
import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame
import ImportedProofs.Discv5PacketEncode.RISCV64SegmentRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem clear_field {xs : List UInt8} (k : Field) (proof : Equal Copy.RISCV64.requirements)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base (fieldSite k)))
    (head : s.regs.get? .x9 = some l.head) (out : s.regs.get? .x21 = some l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (before : previous l s k) (use : k.active l i) (header : k ≠ .wireIV)
    (pos : 552 + xs.length = k.outputOffset) (prior : ClearPrefix (ramView p s) l i xs)
    (rights : CopyRights linked p base (setupField l base s k) (nativeRegion l.inputArea) (nativeRegion (k.owner l)) (fieldTransfer k)) :
    let q := setupField l base s k
    let u := copyStart linked base (fieldTransfer k) q
    BodyReplay linked base stop s (fieldSetupTrace linked l base s k ++ [(q,siteAt linked (fieldTransfer k).site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (fieldTransfer k).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (k.dst l + k.count) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      ClearPrefix (ramView p t) l i (xs ++ k.bytes i) := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) k
  obtain ⟨path,t,tr,effect,resume,img,endPtr,stack,copied⟩ :=
    field_copy proof k region start head out before w.valid loan prior.args.toInputBytes use rights
  obtain ⟨_,_,d,_,n,fill⟩ := field_path k region start head out before
  have fit : Region.Valid ⟨k.dst l,k.count.toNat⟩ := by rw [k.exact_count]; exact loan.dstValid
  let q := setupField l base s k
  have addr : pointer q = k.dst l := by unfold q; rw [pointer,d]; rfl
  have countEq : count q = k.count := by unfold q; rw [count,n]; rfl
  have owned (b) (h : Region.Contains ⟨k.dst l,k.count.toNat⟩ b) :
      (packetScope l f text).exclusive b := by
    rw [k.exact_count] at h
    have inside := loan.dstInside b h
    rw [if_neg header] at inside
    exact .inr (.inl inside.2)
  have keep := copy_frame (base := base) (p := p) (s := q) effect addr countEq fit inject owned
  have same : ramView p q = ramView p s := by unfold ramView view q; rw [fill.same]
  rw [same] at keep
  have body := keep.outside_stack w (by
    intro b h
    rw [k.exact_count] at h
    have dest := loan.dstInside b h
    rw [if_neg header] at dest
    exact .inl dest.1)
  have setup : Preserved s q := fill.preserved
  have jump : Preserved q (copyStart linked base (fieldTransfer k) q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,img,endPtr,stack,(setup.trans jump).trans (copy_preserved effect),body,
    prior.field w k header pos keep copied⟩

end Discv5.PacketEncode.RISCV64
