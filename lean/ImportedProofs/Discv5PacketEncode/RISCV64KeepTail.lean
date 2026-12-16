import ImportedProofs.Discv5PacketEncode.RISCV64AfterMask
import ImportedProofs.Discv5PacketEncode.RISCV64CipherBlock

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

def TailPointer (t : Machine) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) : Prop :=
  t.regs.get? .x25 = some (Segment.sealedBody.dst l f i a)

theorem keep_tail (w : Workspace l f i text)
    (start : AtBody linked p base stop l f i a text 136 s)
    (ptr : s.regs.get? .x10 = some (Segment.sealedBody.dst l f i a))
    (packet : PacketPrefix (ramView p s) l i a) :
    let t := tailSlotState linked s base (Segment.sealedBody.dst l f i a)
    BodyReplay linked base stop s (tailSlotTrace linked s) t ∧
    AtBody linked p base stop l f i a text 137 t ∧ TailPointer t l f i a ∧
    Ambient p s t ∧ ReturnFrame l f text (ramView p s) (ramView p t) ∧
    PacketPrefix (ramView p t) l i a := by
  let t := tailSlotState linked s base (Segment.sealedBody.dst l f i a)
  obtain ⟨path,pc⟩ := tailSlot_path start.pc ptr start.host.words.ready
  obtain ⟨keep,_,stack,regs⟩ := start.host.words.data (sitePC linked base 137)
    .x25 (Segment.sealedBody.dst l f i a) (by decide)
  have frame : BodyFrame l f text (ramView p s) (ramView p t) := .refl w _
  have tail : TailPointer t l f i a := by
    simp [TailPointer,t,tailSlotState,advanceData,read_put_other,read_put]
  exact ⟨path,start.advance pc keep frame regs stack,tail,keep,frame.toReturnFrame,packet⟩

end Discv5.PacketEncode.RISCV64
