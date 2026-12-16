import ImportedProofs.Discv5PacketEncode.ARM64RegKeep
import ImportedProofs.Discv5PacketEncode.ARM64ListFrame
import ImportedProofs.Discv5PacketEncode.ParentFrame

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : State}

variable {f : Discv5.PacketEncode.Frame} {text : Discv5.Baseline.Address → Prop}

theorem save_tail {base : Addr} (rel : Relocations base targets calls)
    (start : Cursor base calls 127 s)
    (sizes : Buffers l i a) (sp : s.sp = f.workingSP)
    (dest : s.readReg64 .x0 = Segment.masked.dst l f i a + Segment.masked.count i a)
    (packet : PacketPrefix s.mem l i a) :
    let t := tailSlotState s
    Path base calls s (tailSlotTrace s) t ∧ Cursor base calls 128 t ∧
    Preserved s t ∧ t.sp = f.workingSP ∧
    t.readReg64 (.gpr 27) = Segment.sealedBody.dst l f i a ∧
    t.mem = s.mem ∧ PacketPrefix t.mem l i a := by
  obtain ⟨path,cursor,saved,ptr,mem⟩ := tailSlot_path rel start
  exact ⟨path,cursor,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ptr.trans sp,
    saved.trans (dest.trans (Segment.next l f sizes).1),mem,packet⟩

end Discv5.PacketEncode.ARM64
