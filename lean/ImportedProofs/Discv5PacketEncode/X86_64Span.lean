import ImportedProofs.Discv5PacketEncode.X86_64Descriptors
import ImportedProofs.Discv5PacketEncode.SegmentBounds
import Proofs.Discv5PacketEncodeX86_64Sealed

namespace Discv5.PacketEncode.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def SegmentArgs (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (kind : Segment) (t : Cpu) : Prop :=
  t.regs.rdi = kind.dst l f i a ∧
  t.regs.rsi = kind.src l f ∧
  t.regs.rdx = kind.count i a

theorem work_areas (arch : f.isa = .x86_64) :
    f.plain.base = f.workingSP ∧
    f.masked.base = f.workingSP + 520#64 ∧
    f.ciphertext.base = f.workingSP + 1040#64 := by
  obtain ⟨first,second,third,_⟩ := f.list_addresses
  have bias : f.listBias = 0 := by rw [Frame.listBias,arch]; rfl
  rw [bias] at first second third
  exact ⟨by simpa using first,second,third⟩

theorem plain_args (rel : Relocations base p calls) (start : Cursor base calls 106 s)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (head : s.regs.rbx = l.head) (sizes : Buffers l i a)
    (length : s.regs.rcx = BitVec.ofNat 64 (clear i a).size - 16#64) :
    let t := toMaskArgs s
    Path base s (toMaskTrace s) t ∧ Cursor base calls 109 t ∧
    SegmentArgs l f i a .plain t ∧ t.mem = s.mem := by
  obtain ⟨run,c,dst,src,len,keep,_⟩ := toMask_path rel start
  refine ⟨run,c,⟨?_,?_,?_⟩,keep⟩
  · rw [dst,sp,Segment.dst,(work_areas arch).1]
  · rw [src,head,Segment.src]
  · rw [len,length,(Segment.counts sizes).1]

theorem masked_args (rel : Relocations base p calls) (start : Cursor base calls 122 s)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (out : s.regs.rax = l.packet.base + 40#64) (sizes : Buffers l i a)
    (header : s.mem.readSize .q (s.regs.rsp + 2344#64) = BitVec.ofNat 64 (clear i a).size) :
    let t := fromMaskState s
    Path base s (fromMaskTrace s) t ∧ Cursor base calls 126 t ∧
    SegmentArgs l f i a .masked t ∧ t.mem = s.mem := by
  obtain ⟨run,c,dst,src,len,_,keep⟩ := fromMask_path rel start
  refine ⟨run,c,⟨dst.trans out,?_,?_⟩,keep⟩
  · rw [src,sp,Segment.src,(work_areas arch).2.1,BitVec.add_assoc]; rfl
  · rw [len,header,(Segment.counts sizes).2.1]

theorem sealed_args (rel : Relocations base p calls) (start : Cursor base calls 140 s)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (out : s.mem.readSize .q (s.regs.rsp + 2360#64) = Segment.sealedBody.dst l f i a)
    (input : EncodedByteList (byteView s.mem) f.ciphertext.base (cipherList i a)) :
    let t := sealedState s
    Path base s (sealedTrace s) t ∧ Cursor base calls 143 t ∧
    SegmentArgs l f i a .sealedBody t ∧ t.mem = s.mem := by
  obtain ⟨run,c,dst,src,len,_,keep⟩ := sealed_path rel start
  refine ⟨run,c,⟨dst.trans out,?_,?_⟩,keep⟩
  · rw [src,sp,Segment.src,(work_areas arch).2.2,BitVec.add_assoc]; rfl
  · have word := input.count
    rw [(work_areas arch).2.2,BitVec.add_assoc] at word
    rw [len,sp,byteView_read64]
    exact word

end Discv5.PacketEncode.X86_64
