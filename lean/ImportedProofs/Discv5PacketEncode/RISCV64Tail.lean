import ImportedProofs.Discv5PacketEncode.RISCV64RegKeep
import ImportedProofs.Discv5PacketEncode.RISCV64ListFrame
import ImportedProofs.Discv5PacketEncode.ParentFrame

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

open EthLibPacket.Networking.Discv5
variable {a : Authdata} {t u : Machine}

variable {f : Discv5.PacketEncode.Frame} {text : Discv5.Baseline.Address → Prop}

open Discv5.Bucket.RISCV64 (advanceData)

theorem save_tail {stop : Address} (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 136))
    (sizes : Buffers l i a) (sp : s.regs.get? .x2 = some f.workingSP)
    (dest : s.regs.get? .x10 = some (Segment.masked.dst l f i a + Segment.masked.count i a))
    (packet : PacketPrefix (ramView p s) l i a) :
    let t := tailSlotState linked s base (Segment.sealedBody.dst l f i a)
    BodyReplay linked base stop s (tailSlotTrace linked s) t ∧
    t.regs.get? .PC = some (sitePC linked base 137) ∧
    Preserved s t ∧ t.regs.get? .x2 = some f.workingSP ∧
    t.regs.get? .x25 = some (Segment.sealedBody.dst l f i a) ∧
    t.mem = s.mem ∧ PacketPrefix (ramView p t) l i a := by
  rw [(Segment.next l f sizes).1] at dest
  obtain ⟨path,cursor⟩ := tailSlot_path pc dest start
  refine ⟨path,cursor,?_,?_,?_,rfl,packet⟩
  · constructor <;> simp [tailSlotState,advanceData,read_put_other]
  · simp [tailSlotState,advanceData,read_put_other,sp]
  · simp [tailSlotState,advanceData,read_put_other,read_put]

end Discv5.PacketEncode.RISCV64
