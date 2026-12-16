import ImportedProofs.Discv5PacketEncode.ARM64AfterMask
import ImportedProofs.Discv5PacketEncode.ARM64CipherBlock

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

def TailPointer (t : State) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) : Prop :=
  t.readReg64 (.gpr 27) = Segment.sealedBody.dst l f i a

theorem keep_tail (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 127 s)
    (ptr : s.readReg64 .x0 = Segment.sealedBody.dst l f i a)
    (packet : PacketPrefix s.mem l i a) :
    let t := tailSlotState s
    Path base calls s (tailSlotTrace s) t ∧
    AtBody base p calls l f i a text 128 t ∧ TailPointer t l f i a ∧
    Ambient s t ∧ ReturnFrame l f text s.mem t.mem ∧
    PacketPrefix t.mem l i a := by
  let t := tailSlotState s
  obtain ⟨path,pc,tail,stack,_⟩ := tailSlot_path rel start.pc
  have keep : Ambient s t := ⟨rfl,rfl,.refl _⟩
  have frame : BodyFrame l f text s.mem t.mem := .refl w _
  have regs : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,start.advance pc keep frame regs stack,tail.trans ptr,keep,frame.toReturnFrame,packet⟩

end Discv5.PacketEncode.ARM64
