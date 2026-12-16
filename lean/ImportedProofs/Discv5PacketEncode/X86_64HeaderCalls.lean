import ImportedProofs.Discv5PacketEncode.X86_64HeaderField
import ImportedProofs.Discv5PacketEncode.X86_64ClearExtras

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_protocol (start : HeaderAt base calls l f i a .protocol xs s)
    (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (byteView s.mem) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (arch : f.isa = .x86_64)
    (pos : 552 + xs.length = 568)
    (rights : CopyRights base p g (s) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) (sitePC base Transfer.copyProtocol.resume)) :
    HeaderMove base p calls g l f i a text .protocol s .version (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,ptr,stack,kept,frame,after⟩ :=
    clear_protocol proof w rel start.pc start.ptr
      literal apart bytes arch start.sp pos start.bytes rights
  exact ⟨_,t,start.advance arch (.copy path effect) resume stack kept
    ((protocol_entry_ambient (p := p) (base := base) s).trans
      (copy_ambient effect)) frame ptr after (.protocol tr)⟩

theorem header_record (start : HeaderAt base calls l f i a .record xs s)
    (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text)
    (use : l.recordUsed i)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64)
    (pos : 552 + xs.length = 722)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion l.output) (sitePC base Transfer.copyRecord.resume)) :
    HeaderMove base p calls g l f i a text .record s .skip (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,_,stack,kept,frame,after⟩ :=
    clear_record proof w use rel start.pc start.regs.head start.ptr
      arch start.sp pos start.bytes rights
  exact ⟨_,t,start.advance arch (.copy path effect) resume stack kept
    ((record_entry_ambient (p := p) (base := base) s l).trans
      (copy_ambient effect)) frame trivial after (.record tr)⟩

theorem header_sequence (start : HeaderAt base calls l f i a .sequence xs s)
    (proof : Equal StoreBE.X86_64.requirements)
    (rel : Relocations base p calls)
    (who : i.flag = 1)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64)
    (rights : SequenceRights base p s text)
    (pos : 552 + xs.length = 607) :
    HeaderMove base p calls g l f i a text .sequence s .publish (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,stack,kept,frame,after⟩ :=
    write_sequence proof rel start.pc start.regs.head start.ptr
      who w arch start.sp rights pos start.bytes
  exact ⟨_,t,start.advance arch (.sequence path effect) resume stack kept
    ((sequence_entry_ambient (p := p) (base := base) s i.sequence.toBitVec).trans
      (sequence_ambient effect)) frame trivial after (.sequence tr)⟩

end Discv5.PacketEncode.X86_64
