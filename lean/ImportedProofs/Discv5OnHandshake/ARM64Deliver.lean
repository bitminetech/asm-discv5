import ImportedProofs.Discv5OnHandshake.ARM64Dispatch
import ImportedProofs.Discv5OnHandshake.Delivery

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
variable {i : OnHandshake.Input} {k : EthLibIdentity.Networking.Discv5.SessionKeys}
variable {c : Driver l code (OnHandshake.updated d i k) b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.ARM64 (Arguments)

open OnHandshake.ARM64 (AtChild Resume Back)
open OnMessagePacket (callSP)

theorem deliver {parent : Address} {q : OnHandshake.Pointers}
    (work : q.work = l.scratch.base)
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (arrival : OnHandshake.Delivery l d i k initial.mem)
    (call : AtChild parent l q .dispatch initial)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (host : PacketHost l code initial)
    (reply : l.origin = .reply)
    (dir : OnHandshake.DirectoryAt l d i k initial.mem b)
    (env : RunHost c (OnHandshake.plaintext i k) 24) :
    Boundary c (OnHandshake.plaintext i k) 24 ∧
    ∃ es v, Execution c (OnHandshake.plaintext i k) 24 es v ∧
      Result c (messageBody (OnHandshake.plaintext i k)) (reference (OnHandshake.plaintext i k).data.toList) v ∧
      OnPing.ARM64.Returned initial v ∧ Protected c (OnHandshake.plaintext i k) 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 89 ∧
      Budget c (parts initial l 24 (messageBody (OnHandshake.plaintext i k)) (reference (OnHandshake.plaintext i k).data.toList))
        (es.map Event.steps).sum ∧ Settlement c (OnHandshake.plaintext i k) 24 es v ∧
      Resume parent l q .dispatch v ∧
      PacketEncode.SameBytes initial.mem v.mem (OnMessagePacket.saves l) ∧
      fixedRegs v = fixedRegs initial := by
  exact handshake_handled work (OnHandshake.updated_valid valid i k) arch arrival.input call
    held host reply (arrival.handler dir c.child) env

end Discv5.HandleMessage.ARM64
