import ImportedProofs.Discv5PacketEncode.ARM64Descriptors
import ImportedProofs.Discv5PacketEncode.SegmentBounds
import Proofs.Discv5PacketEncodeARM64Sealed

namespace Discv5.PacketEncode.ARM64
open Arm64
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def SegmentArgs (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (kind : Segment) (t : State) : Prop :=
  t.readReg64 .x0 = kind.dst l f i a ∧
  t.readReg64 .x1 = kind.src l f ∧
  t.readReg64 .x2 = kind.count i a

theorem work_areas (arch : f.isa = .arm64) :
    f.plain.base = f.workingSP ∧
    f.masked.base = f.workingSP + 520#64 ∧
    f.ciphertext.base = f.workingSP + 1040#64 := by
  obtain ⟨first,second,third,_⟩ := f.list_addresses
  have bias : f.listBias = 0 := by rw [Frame.listBias,arch]; rfl
  rw [bias] at first second third
  exact ⟨by simpa using first,second,third⟩

theorem plain_args (rel : Relocations base p calls) (start : Cursor base calls 108 s)
    (arch : f.isa = .arm64) (sp : s.sp = f.workingSP)
    (head : s.readReg64 (.gpr 19) = l.head) (sizes : Buffers l i a)
    (header : s.readReg64 (.gpr 25) = BitVec.ofNat 64 (clear i a).size) :
    let t := toMaskArgs s
    Path base calls s (toMaskTrace s) t ∧ Cursor base calls 111 t ∧
    SegmentArgs l f i a .plain t ∧ t.mem = s.mem := by
  obtain ⟨run,c,dst,src,len,keep,_⟩ := toMask_path rel start
  refine ⟨run,c,⟨?_,?_,?_⟩,keep⟩
  · rw [dst,sp,Segment.dst,(work_areas arch).1]
  · rw [src,head,Segment.src]
  · rw [len,header,(Segment.counts sizes).1]

theorem masked_args (rel : Relocations base p calls) (start : Cursor base calls 124 s)
    (arch : f.isa = .arm64) (sp : s.sp = f.workingSP)
    (out : s.readReg64 .x0 = l.packet.base + 40#64) (sizes : Buffers l i a)
    (header : s.readReg64 (.gpr 25) = BitVec.ofNat 64 (clear i a).size) :
    let t := fromMaskArgs s
    Path base calls s (fromMaskTrace s) t ∧ Cursor base calls 126 t ∧
    SegmentArgs l f i a .masked t ∧ t.mem = s.mem := by
  obtain ⟨run,c,src,len,keep,_⟩ := fromMask_path rel start
  refine ⟨run,c,⟨out,?_,?_⟩,keep⟩
  · rw [src,sp,Segment.src,(work_areas arch).2.1,BitVec.add_assoc]; rfl
  · rw [len,header,(Segment.counts sizes).2.1]

theorem sealed_args (rel : Relocations base p calls) (start : Cursor base calls 142 s)
    (arch : f.isa = .arm64) (sp : s.sp = f.workingSP)
    (out : s.readReg64 (.gpr 27) = Segment.sealedBody.dst l f i a)
    (input : EncodedByteList s.mem f.ciphertext.base (cipherList i a))
    (grant : s.mem.canRead (s.sp + 1056#64) 8 = true) :
    let t := sealedArgs s (Segment.sealedBody.count i a)
    Path base calls s (sealedTrace s) t ∧ Cursor base calls 146 t ∧
    SegmentArgs l f i a .sealedBody t ∧ t.mem = s.mem := by
  have read : s.mem.read64 (s.sp + 1056#64) = Segment.sealedBody.count i a := by
    have word := input.count
    rw [(work_areas arch).2.2,BitVec.add_assoc] at word
    rw [sp]
    exact word
  obtain ⟨run,c,dst,src,len,_,keep⟩ := sealed_path rel start grant read
  refine ⟨run,c,⟨dst.trans out,?_,len⟩,keep⟩
  rw [src,sp,Segment.src,(work_areas arch).2.2,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.ARM64
