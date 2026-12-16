import ImportedProofs.Discv5PacketEncode.ARM64Supply
import ImportedProofs.Discv5PacketEncode.ARM64BodyHost

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem plain_pass (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (host : HeaderHost base p l f text s)
    (start : Cursor base calls 108 s)
    (regs : BodyRegisters s l i a) (sp : s.sp = f.workingSP)
    (slots : PlainSlots s.mem l f i a) :
    let q := toMaskArgs s
    let u := copyStart base p (segmentTransfer .plain) q
    ∃ t trace, Path base calls s
      ((toMaskTrace s) ++ [(q,.bl ((segmentTransfer Segment.plain).disp base p))]) u ∧ CopyEffect u t trace ∧
      SegmentArgs l f i a .plain q ∧ q.sp = f.workingSP ∧
      Cursor base calls 112 t ∧ HeaderHost base p l f text t ∧
      BodyRegisters t l i a ∧ t.sp = f.workingSP ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      MaskReady t.mem l f i a := by
  let q := toMaskArgs s
  let u := copyStart base p (segmentTransfer .plain) q
  obtain ⟨path,atCall,args,_⟩ :=
    plain_args rel start arch sp regs.head sizes regs.header
  have platform : Ambient s q := ⟨rfl,rfl,.refl _⟩
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.sp = f.workingSP := sp
  have qhost : HeaderHost base p l f text q :=
    host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .plain
  obtain ⟨jump,t,tr,effect,resume,_,ret,kept,frame,ready⟩ :=
    copy_plain proof rel atCall w sizes args slots rights
  have entered : Ambient s u := ⟨rfl,rfl,.refl _⟩
  have ambient := entered.trans (copy_ambient proof effect)
  have stackEnd := ret.trans stack
  have same : BodyFrame l f text s.mem t.mem := frame
  exact ⟨t,tr,path.append jump,effect,args,stack,resume,host.transport ambient same,
    regs.transport (hold.trans kept),stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.ARM64
