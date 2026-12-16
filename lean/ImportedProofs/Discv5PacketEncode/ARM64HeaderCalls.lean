import ImportedProofs.Discv5PacketEncode.ARM64HeaderField
import ImportedProofs.Discv5PacketEncode.ARM64ClearExtras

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_protocol (start : HeaderAt base calls l f i a .protocol xs s)
    (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (literal : Crypto.Baseline.Region.Valid ⟨base + protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + protocolOffset,6⟩ l.output)
    (bytes : Bytes s.mem (base + protocolOffset) [100,105,115,99,118,53])
    (pos : 552 + xs.length = 568)
    (rights : CopyRights base p (s) ⟨base + protocolOffset,6⟩ (nativeRegion l.output)) :
    HeaderMove base p calls l f i a text .protocol s .version (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,ptr,stack,kept,frame,after⟩ :=
    clear_protocol proof w rel start.pc start.ptr
      literal apart bytes pos start.bytes rights
  exact ⟨_,t,start.advance (.copy path effect) resume stack kept
    ((protocol_entry_ambient (p := p) (base := base) s).trans
      (copy_ambient proof effect)) frame ptr after (.protocol tr)⟩

theorem header_record (start : HeaderAt base calls l f i a .record xs s)
    (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text)
    (use : l.recordUsed i)
    (rel : Relocations base p calls)
    (read : ∀ n : Nat, n = 208 ∨ n = 216 → s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true)
    (pos : 552 + xs.length = 722)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion l.output)) :
    HeaderMove base p calls l f i a text .record s .skip (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,_,stack,kept,frame,after⟩ :=
    clear_record proof w use rel start.pc start.regs.head start.ptr
      read pos start.bytes rights
  exact ⟨_,t,start.advance (.copy path effect) resume stack kept
    ((record_entry_ambient (p := p) (base := base) s l).trans
      (copy_ambient proof effect)) frame trivial after (.record tr)⟩

theorem header_sequence (start : HeaderAt base calls l f i a .sequence xs s)
    (proof : Equal StoreBE.ARM64.requirements)
    (rel : Relocations base p calls)
    (grant : s.mem.canRead (l.head+88#64) 8 = true)
    (who : i.flag = 1)
    (w : Workspace l f i text)
    (rights : SequenceRights base p s l text)
    (pos : 552 + xs.length = 607) :
    HeaderMove base p calls l f i a text .sequence s .publish (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,stack,kept,frame,after⟩ :=
    write_sequence proof rel start.pc start.regs.head grant start.ptr
      who w start.sp rights pos start.bytes
  exact ⟨_,t,start.advance (.sequence path effect) resume stack kept
    ((sequence_entry_ambient (p := p) (base := base) s i.sequence.toBitVec).trans
      (sequence_ambient proof effect)) frame trivial after (.sequence tr)⟩

end Discv5.PacketEncode.ARM64
