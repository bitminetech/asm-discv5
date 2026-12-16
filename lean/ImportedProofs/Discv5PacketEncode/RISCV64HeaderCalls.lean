import ImportedProofs.Discv5PacketEncode.RISCV64HeaderField
import ImportedProofs.Discv5PacketEncode.RISCV64ClearExtras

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem header_protocol (start : HeaderAt linked p base l f i a .protocol xs s)
    (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (ramView p s) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (inject : UniqueBacking p l f text)
    (pos : 552 + xs.length = 568)
    (rights : CopyRights linked p base (protocolArgs s base) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) Transfer.copyProtocol) :
    HeaderMove linked p base stop l f i a text .protocol s .version (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,code,ptr,stack,kept,frame,after⟩ :=
    clear_protocol proof w region start.pc.1 start.ptr
      literal apart bytes inject pos start.bytes rights
  exact ⟨_,t,start.advance (.copy path effect) ⟨resume,code⟩ stack kept
    ((protocol_entry_ambient (p := p) (linked := linked) (base := base) s).trans
      (copy_ambient effect)) frame ptr after (.protocol tr)⟩

theorem header_record (start : HeaderAt linked p base l f i a .record xs s)
    (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text)
    (use : l.recordUsed i)
    (region : ∀ t, Setup s t → Ready linked p t base stop)
    (read : ∀ t, Setup s t → ∀ n : Nat, n = 208 ∨ n = 216 →
      WordRead p t (l.head + BitVec.ofNat 64 n))
    (ready : Ready linked p (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) base stop)
    (inject : UniqueBacking p l f text)
    (pos : 552 + xs.length = 722)
    (rights : CopyRights linked p base (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) (nativeRegion l.inputArea) (nativeRegion l.output) Transfer.copyRecord) :
    HeaderMove linked p base stop l f i a text .record s .skip (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,code,_,stack,kept,frame,after⟩ :=
    clear_record proof w use region read start.pc.1 start.regs.head start.ptr
      ready inject pos start.bytes rights
  exact ⟨_,t,start.advance (.copy path effect) ⟨resume,code⟩ stack kept
    ((record_entry_ambient (p := p) (linked := linked) (base := base) s l).trans
      (copy_ambient effect)) frame trivial after (.record tr)⟩

theorem header_sequence (start : HeaderAt linked p base l f i a .sequence xs s)
    (proof : Equal StoreBE.RISCV64.requirements)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (grant : WordRead p (put s .nextPC (fallPC linked base 96)) (l.head+88#64))
    (who : i.flag = 1)
    (w : Workspace l f i text)
    (unique : UniqueBacking p l f text)
    (rights : SequenceRights linked base p (sequenceArgs s base i.sequence.toBitVec) l text)
    (aligned : Sail.BitVec.access (sequencePC base) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98)) =
      .ok true (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98)))
    (pos : 552 + xs.length = 607) :
    HeaderMove linked p base stop l f i a text .sequence s .publish (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,code,stack,kept,frame,after⟩ :=
    write_sequence proof region start.pc.1 start.regs.head grant start.ptr
      who w unique start.sp rights aligned zca pos start.bytes
  exact ⟨_,t,start.advance (.sequence path effect) ⟨resume,code⟩ stack kept
    ((sequence_entry_ambient (p := p) (linked := linked) (base := base) s i.sequence.toBitVec).trans
      (sequence_ambient effect)) frame trivial after (.sequence tr)⟩

end Discv5.PacketEncode.RISCV64
