import ImportedProofs.Discv5OnMessagePacket.ARM64Dispatch
import ImportedProofs.Discv5OnMessagePacket.Routing
import Equal.Discv5HandleMessageARM64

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

structure ServiceHost (c : Driver l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  request : RequestHost c offset tag body outcome
  room : ∀ h, outcome.dispatch = some h →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base
  loader : ∀ id xs h t, outcome = .identified id xs (some h) →
    Reaches c (handoffParts initial l offset body outcome h) t →
    ∃ r, OnNodes.Views r initial.mem ∧
      Mapping (childLayout l (c.child h)) initial.mem d b id xs code t r h (c.select id xs h t)

structure RunHost (c : Driver l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  shortRead : plaintext.size < 2 → (pushed initial 6).mem.canRead (l.plaintext.base + 16#64) 8 = true
  shortExit : plaintext.size < 2 → ∀ q, (stack initial).Contains q → (pushed initial 6).mem.canRead q 1 = true
  dispatch : 2 ≤ plaintext.size →
    ServiceHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)
  returnHost : 2 ≤ plaintext.size → ReturnHost c offset (messageBody plaintext) (reference plaintext.data.toList)

theorem packet_handle {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (input : Incoming l initial.mem plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (live : initial.status = .Running)
    (ptr : initial.sp = l.sp - 96#64) (aligned : initial.sp.toNat % 16 = 0)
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
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v := by
  have origin := packet_origin valid arch input args live ptr aligned host
  have entry : Boundary c plaintext 24 := by
    refine ⟨origin,env.shortRead,env.shortExit,?_,env.returnHost⟩
    intro long
    have ready := env.dispatch long
    exact ⟨ready.request,
      arch,
      reply,
      ready.room,
      fun id xs h sel => handler_needs reply data.before _ (data.directory id xs h sel),
      ready.loader⟩
  obtain ⟨⟨es,v,run⟩,bound⟩ := ARM64.discv5_handle_message.equal.termination l code d b initial c plaintext 24 entry
  obtain ⟨length,steps,budget⟩ := bound es v run
  exact ⟨entry,es,v,run,
    ARM64.discv5_handle_message.equal.reference l code d b initial c plaintext 24 entry es v run,
    ARM64.discv5_handle_message.equal.abi l code d b initial c plaintext 24 entry es v run,
    ARM64.discv5_handle_message.equal.memorySafety.2 l code d b initial c plaintext 24 entry es v run,
    length,steps,budget,
    ARM64.discv5_handle_message.equal.effects l code d b initial c plaintext 24 entry es v run⟩

end Discv5.HandleMessage.ARM64
