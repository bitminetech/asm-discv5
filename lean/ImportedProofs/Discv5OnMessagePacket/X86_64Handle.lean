import ImportedProofs.Discv5OnMessagePacket.X86_64Dispatch
import ImportedProofs.Discv5OnMessagePacket.Routing
import Equal.Discv5HandleMessageX86_64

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

structure ServiceHost (c : Driver auth l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  request : RequestHost c offset tag body outcome
  valid : ∀ j, canonical (sitePC initial.rip j) = true
  destination : ∀ h, outcome.dispatch = some h → canonical (childPC initial.rip (callee h)) = true
  room : ∀ h, outcome.dispatch = some h →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base
  loader : ∀ id xs h t, outcome = .identified id xs (some h) →
    Reaches c (handoffParts initial l offset body outcome h) t →
    ∃ r, OnNodes.Views r (byteView initial.mem) ∧
      Mapping auth (childLayout l (c.child h)) (byteView initial.mem) d b id xs code t r h (c.select id xs h t)

structure RunHost (c : Driver auth l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  dispatch : 2 ≤ plaintext.size →
    ServiceHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)

theorem packet_handle {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (input : Incoming l (byteView initial.mem) plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (live : initial.ms = none) (forward : initial.flags.df = false)
    (ptr : initial.regs.rsp = l.sp - 64#64) (aligned : initial.regs.rsp.toNat % 16 = 8)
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
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v := by
  have origin := packet_origin valid arch input args live forward ptr aligned host
  have entry : Boundary c plaintext 24 := by
    refine ⟨origin,?_⟩
    intro long
    have ready := env.dispatch long
    exact ⟨ready.request,
      arch,
      reply,
      ready.valid,
      ready.destination,
      ready.room,
      fun id xs h sel => handler_needs reply data.before _ (data.directory id xs h sel),
      ready.loader⟩
  obtain ⟨⟨es,v,run⟩,bound⟩ := X86_64.discv5_handle_message.equal.termination auth l code d b initial c plaintext 24 entry
  obtain ⟨length,steps,budget⟩ := bound es v run
  exact ⟨entry,es,v,run,
    X86_64.discv5_handle_message.equal.reference auth l code d b initial c plaintext 24 entry es v run,
    X86_64.discv5_handle_message.equal.abi auth l code d b initial c plaintext 24 entry es v run,
    X86_64.discv5_handle_message.equal.memorySafety.2 auth l code d b initial c plaintext 24 entry es v run,
    length,steps,budget,
    X86_64.discv5_handle_message.equal.effects auth l code d b initial c plaintext 24 entry es v run⟩

end Discv5.HandleMessage.X86_64
