import ImportedProofs.Discv5OnMessagePacket.ARM64Shield
import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnMessagePacket (callSP retained_outside saves_inside)
open PacketEncode (SameBytes)

theorem dispatch_saved {es v} (valid : l.Valid d) (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (ptr : initial.sp = callSP l) :
    SameBytes initial.mem v.mem (OnMessagePacket.saves l) :=
  ⟨(saves_inside valid).1,fun q h => outer_bytes env run (held q h)
    (retained_outside valid (depth := 96) (by decide) ptr (.inr h))⟩

end Discv5.HandleMessage.ARM64
