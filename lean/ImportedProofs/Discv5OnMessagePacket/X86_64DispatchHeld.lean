import ImportedProofs.Discv5OnMessagePacket.X86_64Shield
import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnMessagePacket (callSP retained_outside saves_inside)
open PacketEncode (SameBytes)

theorem dispatch_saved {es v} (valid : l.Valid d) (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (ptr : initial.regs.rsp = callSP l) :
    SameBytes (byteView initial.mem) (byteView v.mem) (OnMessagePacket.saves l) :=
  ⟨(saves_inside valid).1,fun q h => outer_bytes env run (held q h)
    (retained_outside valid (depth := 56) (by decide) ptr (.inr h))⟩

end Discv5.HandleMessage.X86_64
