import ImportedProofs.Discv5PacketEncode.WireAppend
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

theorem wire_iv (proof : Equal Copy.RISCV64.requirements)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base (fieldSite Field.wireIV)))
    (head : s.regs.get? .x9 = some l.head) (out : s.regs.get? .x21 = some l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (wire : WireStart (ramView p s) l f i a)
    (rights : CopyRights linked p base (setupField l base s Field.wireIV) (nativeRegion l.inputArea) (nativeRegion (Field.wireIV.owner l)) (fieldTransfer Field.wireIV)) :
    let q := setupField l base s Field.wireIV
    let u := copyStart linked base (fieldTransfer Field.wireIV) q
    BodyReplay linked base stop s (fieldSetupTrace linked l base s Field.wireIV ++ [(q,siteAt linked (fieldTransfer Field.wireIV).site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (fieldTransfer Field.wireIV).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (Field.wireIV.dst l + Field.wireIV.count) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      WithIV (ramView p t) l f i a := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) .wireIV
  obtain ⟨path,t,tr,effect,resume,img,endPtr,stack,copied⟩ :=
    field_copy proof .wireIV region start head out trivial w.valid loan wire.input trivial rights
  refine ⟨path,t,tr,effect,resume,img,endPtr,stack,wire.put_iv w sizes ?_ copied⟩
  obtain ⟨_,_,d,_,n,fill⟩ := field_path .wireIV region start head out trivial
  have fit : Region.Valid ⟨Field.wireIV.dst l,Field.wireIV.count.toNat⟩ := loan.dstValid
  let q := setupField l base s .wireIV
  have addr : pointer q = Field.wireIV.dst l := by unfold q; rw [pointer,d]; rfl
  have countEq : count q = Field.wireIV.count := by unfold q; rw [count,n]; rfl
  have owned (b) (h : Region.Contains ⟨Field.wireIV.dst l,Field.wireIV.count.toNat⟩ b) :
      (packetScope l f text).exclusive b := .inr (.inr (by simpa using loan.dstInside b h))
  have keep := copy_frame (base := base) (p := p) (s := q) effect addr countEq fit inject owned
  have same : ramView p q = ramView p s := by unfold ramView view q; rw [fill.same]
  rw [same] at keep
  exact keep

theorem wire_mask (proof : Equal Copy.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.masked).site))
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (args : SegmentArgs l f i a Segment.masked s)
    (wire : WithIV (ramView p s) l f i a)
    (rights : CopyRights linked p base s (nativeRegion (Segment.masked.inputOwner l f))
      (nativeRegion (Segment.masked.outputOwner l f)) (segmentTransfer Segment.masked)) :
    let u := copyStart linked base (segmentTransfer Segment.masked) s
    BodyReplay linked base stop s [(s,siteAt linked (segmentTransfer Segment.masked).site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.masked).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (Segment.masked.dst l f i a + Segment.masked.count i a) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      PacketPrefix (ramView p t) l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .masked
  obtain ⟨path,t,tr,effect,resume,img,endPtr,stack,copied⟩ :=
    segment_copy proof .masked start pc sizes bounds args wire.mask rights
  refine ⟨path,t,tr,effect,resume,img,endPtr,stack,wire.put_mask w sizes ?_ copied⟩
  have addr : pointer s = Segment.masked.dst l f i a := by rw [pointer,args.1]; rfl
  have countEq : count s = Segment.masked.count i a := by rw [count,args.2.2]; rfl
  exact copy_frame (base := base) (p := p) effect addr countEq bounds.target.1 inject
    (fun b h => .inr (.inr (bounds.target.2 b h)))

theorem wire_body (proof : Equal Copy.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.sealedBody).site))
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (args : SegmentArgs l f i a Segment.sealedBody s)
    (wire : PacketPrefix (ramView p s) l i a)
    (sealed : EncodedByteList (ramView p s) f.ciphertext.base (cipherList i a))
    (rights : CopyRights linked p base s (nativeRegion (Segment.sealedBody.inputOwner l f))
      (nativeRegion (Segment.sealedBody.outputOwner l f)) (segmentTransfer Segment.sealedBody)) :
    let u := copyStart linked base (segmentTransfer Segment.sealedBody) s
    BodyReplay linked base stop s [(s,siteAt linked (segmentTransfer Segment.sealedBody).site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.sealedBody).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (Segment.sealedBody.dst l f i a + Segment.sealedBody.count i a) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Outputs (ramView p t) l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .sealedBody
  obtain ⟨path,t,tr,effect,resume,img,endPtr,stack,copied⟩ :=
    segment_copy proof .sealedBody start pc sizes bounds args sealed rights
  refine ⟨path,t,tr,effect,resume,img,endPtr,stack,wire.put_body w sizes ?_ copied⟩
  have addr : pointer s = Segment.sealedBody.dst l f i a := by rw [pointer,args.1]; rfl
  have countEq : count s = Segment.sealedBody.count i a := by rw [count,args.2.2]; rfl
  exact copy_frame (base := base) (p := p) effect addr countEq bounds.target.1 inject
    (fun b h => .inr (.inr (bounds.target.2 b h)))

end Discv5.PacketEncode.RISCV64
