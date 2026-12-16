import ImportedProofs.Discv5PacketEncode.X86_64Supply
import ImportedProofs.Discv5PacketEncode.X86_64BodyHost

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem plain_pass (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (host : HeaderHost base p g l f text s)
    (start : Cursor base calls 106 s)
    (regs : BodyRegisters s l i) (sp : s.regs.rsp = f.workingSP)
    (lengths : Lengths s i a)
    (length : s.regs.rcx = BitVec.ofNat 64 (clear i a).size - 16#64)
    (slots : PlainSlots (byteView s.mem) l f i a) :
    let q := toMaskArgs s
    let u := copyStart base p (segmentTransfer .plain) q
    ∃ t trace, Path base s
      ((toMaskTrace s) ++ [(q,⟨.call (.rel ((segmentTransfer Segment.plain).disp base p)),5⟩)]) u ∧ CopyEffect g u t trace ∧
      SegmentArgs l f i a .plain q ∧ q.regs.rsp = f.workingSP ∧
      Cursor base calls 110 t ∧ HeaderHost base p g l f text t ∧
      BodyRegisters t l i ∧ t.regs.rsp = f.workingSP ∧
      Lengths t i a ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      MaskReady (byteView t.mem) l f i a := by
  let q := toMaskArgs s
  let u := copyStart base p (segmentTransfer .plain) q
  obtain ⟨path,atCall,args,_⟩ :=
    plain_args rel start arch sp regs.head sizes length
  have platform : Ambient s q := rfl
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.regs.rsp = f.workingSP := sp
  have qhost : HeaderHost base p g l f text q :=
    host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost arch stack .plain
  obtain ⟨jump,t,tr,effect,resume,_,ret,kept,frame,ready⟩ :=
    copy_plain proof rel atCall w sizes arch stack args slots rights
  have entered : Ambient s u := rfl
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd := ret.trans stack
  have same : BodyFrame l f text (byteView s.mem) (byteView t.mem) := frame
  exact ⟨t,tr,path.append jump,effect,args,stack,resume,host.transport ambient same,
    regs.transport (hold.trans kept),stackEnd,lengths.transport same arch sp stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.X86_64
