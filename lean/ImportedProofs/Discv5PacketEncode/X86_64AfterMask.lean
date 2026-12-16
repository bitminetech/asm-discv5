import ImportedProofs.Discv5PacketEncode.X86_64WirePrefix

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

theorem wire_header (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls g l f i a text 122 s)
    (dst : s.regs.rax = l.packet.base + 40#64) (iv : WithIV (byteView s.mem) l f i a) :
    ∃ trace t, SupplyBlock base p calls g l f i a .masked s trace t ∧
      AtBody base p calls g l f i a text 127 t ∧ t.regs.rax = Segment.sealedBody.dst l f i a ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      PacketPrefix (byteView t.mem) l i a := by
  let q := fromMaskState s
  obtain ⟨path,atCall,args,_⟩ :=
    masked_args rel start.pc arch start.stack dst sizes start.lengths.1
  have platform : Ambient s q := rfl
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.regs.rsp = f.workingSP := start.stack
  have qhost : HeaderHost base p g l f text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost arch stack .masked
  obtain ⟨jump,t,tr,effect,resume,endPtr,ret,kept,frame,ready⟩ :=
    wire_mask proof rel atCall w sizes arch stack args iv rights
  have entered : Ambient s (copyStart base p (segmentTransfer .masked) q) :=
    rfl
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd : t.regs.rsp = s.regs.rsp := ret
  have same : BodyFrame l f text (byteView s.mem) (byteView t.mem) := frame
  rw [(Segment.next l f sizes).1] at endPtr
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key base p (k := segmentTransfer .masked) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance arch resume ambient same (hold.trans kept) stackEnd,
    endPtr,ambient,same,ready⟩

theorem after_mask (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls g l f i a text 115 s) (masked : Masked (byteView s.mem) l f i a) :
    ∃ first mid second t,
      SupplyBlock base p calls g l f i a .iv s first mid ∧ SupplyBlock base p calls g l f i a .masked mid second t ∧
      AtBody base p calls g l f i a text 127 t ∧ t.regs.rax = Segment.sealedBody.dst l f i a ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      PacketPrefix (byteView t.mem) l i a := by
  obtain ⟨first,mid,run,atHeader,ptr,keep,frame,iv⟩ :=
    wire_prefix proof w sizes rel arch start masked
  obtain ⟨second,t,rest,atTail,tailPtr,stable,same,wire⟩ :=
    wire_header proof w sizes arch rel atHeader ptr iv
  exact ⟨first,mid,second,t,run,rest,atTail,tailPtr,keep.trans stable,frame.join same,wire⟩

end Discv5.PacketEncode.X86_64
