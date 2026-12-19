import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5OnMessagePacket.X86_64Handled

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


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.X86_64 (Arguments)

open OnHandshake.X86_64 (AtChild Resume Back)
open OnMessagePacket (callSP)

theorem handshake_back (abi : OnPing.X86_64.Returned s t) : Back s t := by
  obtain ⟨bx,bp,r12,r13,r14,r15⟩ := abi.saved
  exact ⟨abi.pc,abi.sp,abi.running,r15,r12,bx,bp,r14,r13⟩

theorem handshake_handled {parent : Address} {q : OnHandshake.Pointers}
    (work : q.work = l.scratch.base)
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (input : Incoming l (byteView initial.mem) plaintext 24)
    (call : AtChild parent l q .dispatch initial)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (host : PacketHost auth l code initial)
    (reply : l.origin = .reply)
    (data : HandlerState l d b (byteView initial.mem) (reference plaintext.data.toList) c.child)
    (env : RunHost c plaintext 24) :
    Boundary c plaintext 24 ∧
    ∃ es v, Execution c plaintext 24 es v ∧
      Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
      OnPing.X86_64.Returned initial v ∧ Protected c plaintext 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 79 ∧
      Budget c (parts initial l 24 (messageBody plaintext) (reference plaintext.data.toList))
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v ∧
      Resume parent l q .dispatch v ∧
      PacketEncode.SameBytes (byteView initial.mem) (byteView v.mem) (OnMessagePacket.saves l) ∧
      fixedRegs v = fixedRegs initial := by
  have arguments : Arguments l.scratch.base q.slot initial .dispatch := by
    rw [← work]
    exact call.args.2
  obtain ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled⟩ :=
    packet_handle valid arch input arguments call.live call.forward (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) host reply data env
  exact ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled,
    (handshake_back abi).resume arch call,
    dispatch_saved valid entry run held call.sp,abi.fixed⟩

end Discv5.HandleMessage.X86_64
