import ImportedProofs.Discv5PacketEncode.ARM64WirePrefix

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

theorem wire_header (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 124 s)
    (dst : s.readReg64 .x0 = l.packet.base + 40#64) (iv : WithIV s.mem l f i a) :
    ∃ trace t, SupplyBlock base p calls l f i a .masked s trace t ∧
      AtBody base p calls l f i a text 127 t ∧ t.readReg64 .x0 = Segment.sealedBody.dst l f i a ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      PacketPrefix t.mem l i a := by
  let q := fromMaskArgs s
  obtain ⟨path,atCall,args,_⟩ :=
    masked_args rel start.pc arch start.stack dst sizes start.regs.header
  have platform : Ambient s q := ⟨rfl,rfl,.refl _⟩
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.sp = f.workingSP := start.stack
  have qhost : HeaderHost base p l f text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .masked
  obtain ⟨jump,t,tr,effect,resume,endPtr,ret,kept,frame,ready⟩ :=
    wire_mask proof rel atCall w sizes args iv rights
  have entered : Ambient s (copyStart base p (segmentTransfer .masked) q) :=
    ⟨rfl,rfl,.refl _⟩
  have ambient := entered.trans (copy_ambient proof effect)
  have stackEnd : t.sp = s.sp := ret
  have same : BodyFrame l f text s.mem t.mem := frame
  rw [(Segment.next l f sizes).1] at endPtr
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key base p (k := segmentTransfer .masked) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance resume ambient same (hold.trans kept) stackEnd,
    endPtr,ambient,same,ready⟩

theorem after_mask (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 117 s) (masked : Masked s.mem l f i a) :
    ∃ first mid second t,
      SupplyBlock base p calls l f i a .iv s first mid ∧ SupplyBlock base p calls l f i a .masked mid second t ∧
      AtBody base p calls l f i a text 127 t ∧ t.readReg64 .x0 = Segment.sealedBody.dst l f i a ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      PacketPrefix t.mem l i a := by
  obtain ⟨first,mid,run,atHeader,ptr,keep,frame,iv⟩ :=
    wire_prefix proof w sizes rel start masked
  obtain ⟨second,t,rest,atTail,tailPtr,stable,same,wire⟩ :=
    wire_header proof w sizes arch rel atHeader ptr iv
  exact ⟨first,mid,second,t,run,rest,atTail,tailPtr,keep.trans stable,frame.join same,wire⟩

end Discv5.PacketEncode.ARM64
