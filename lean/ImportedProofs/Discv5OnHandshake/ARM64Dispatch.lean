import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5OnMessagePacket.ARM64Handled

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


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.ARM64 (Arguments)

open OnHandshake.ARM64 (AtChild Resume Back)
open OnMessagePacket (callSP)

theorem handshake_back (abi : OnPing.ARM64.Returned s t) : Back s t :=
  ⟨abi.pc,abi.sp,abi.running,abi.saved 28 (by decide) (by decide),
    abi.saved 21 (by decide) (by decide),abi.saved 19 (by decide) (by decide),
    abi.saved 20 (by decide) (by decide),abi.saved 23 (by decide) (by decide),
    abi.saved 22 (by decide) (by decide)⟩

theorem handshake_handled {parent : Address} {q : OnHandshake.Pointers}
    (work : q.work = l.scratch.base)
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (input : Incoming l initial.mem plaintext 24)
    (call : AtChild parent l q .dispatch initial)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (host : PacketHost l code initial)
    (reply : l.origin = .reply)
    (data : HandlerState l d b initial.mem (reference plaintext.data.toList) c.child)
    (env : RunHost c plaintext 24) :
    Boundary c plaintext 24 ∧
    ∃ es v, Execution c plaintext 24 es v ∧
      Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
      OnPing.ARM64.Returned initial v ∧ Protected c plaintext 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 89 ∧
      Budget c (parts initial l 24 (messageBody plaintext) (reference plaintext.data.toList))
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v ∧
      Resume parent l q .dispatch v ∧
      PacketEncode.SameBytes initial.mem v.mem (OnMessagePacket.saves l) ∧
      fixedRegs v = fixedRegs initial := by
  have arguments : Arguments l.scratch.base q.slot initial .dispatch := by
    rw [← work]
    exact call.args.2
  obtain ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled⟩ :=
    packet_handle valid arch input arguments call.live (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) host reply data env
  exact ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled,
    (handshake_back abi).resume arch call,
    dispatch_saved valid entry run held call.sp,abi.fixed⟩

end Discv5.HandleMessage.ARM64
