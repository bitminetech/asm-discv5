import ImportedProofs.Discv5OnMessagePacket.RISCV64Dispatch
import ImportedProofs.Discv5OnMessagePacket.Routing
import Equal.Discv5HandleMessageRISCV64

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.RISCV64 (Arguments)

structure ServiceHost (c : Driver p base l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  request : RequestHost c offset tag body outcome
  region : ∀ s, Reaches c (preRoute base initial l offset body outcome) s → RegionReady p s base (link initial)
  destination : ∀ h, outcome.dispatch = some h → Sail.BitVec.access (childPC base (callee h)) 0 = 0#1
  room : ∀ h, outcome.dispatch = some h →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base
  loader : ∀ id xs h t, outcome = .identified id xs (some h) →
    Reaches c (handoffParts base initial l offset body outcome h) t →
    ∃ r, OnNodes.Views r (ramView p initial) ∧
      Mapping p (childPC base (callee h)) (childLayout l (c.child h)) (ramView p initial) d b id xs code t r h (c.select id xs h t)

structure RunHost (c : Driver p base l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  shortRegion : plaintext.size < 2 → RegionReady p (pushState p initial base 13) base (link initial)
  shortRead : plaintext.size < 2 → ∀ t, Kept (pushState p initial base 13) t →
    t.mem = (pushState p initial base 13).mem → WordRead p t (l.plaintext.base + 16#64)
  shortExit : plaintext.size < 2 →
    ExitPlatform p initial (headState base l plaintext.size (pushState p initial base 13)) base
  dispatch : 2 ≤ plaintext.size →
    ServiceHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)
  returnHost : 2 ≤ plaintext.size → ReturnHost c offset (messageBody plaintext) (reference plaintext.data.toList)

theorem packet_handle {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (input : Incoming l (ramView p initial) plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (pc : initial.regs.get? .PC = some base)
    (reg : initial.regs.get? .x2 = some (stackPointer initial))
    (ptr : (stackPointer initial) = l.sp - 112#64) (aligned : (stackPointer initial).toNat % 16 = 0)
    (host : PacketHost p base l code initial)
    (reply : l.origin = .reply)
    (data : HandlerState l d b (ramView p initial) (reference plaintext.data.toList) c.child)
    (env : RunHost c plaintext 24) :
    Boundary c plaintext 24 ∧
    ∃ es v, Execution c plaintext 24 es v ∧
      Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
      OnPing.RISCV64.Returned initial v ∧ Protected c plaintext 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 110 ∧
      Budget c (parts base initial l 24 (messageBody plaintext) (reference plaintext.data.toList))
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v := by
  have origin := packet_origin valid arch input args pc reg ptr aligned host
  have entry : Boundary c plaintext 24 := by
    refine ⟨origin,env.shortRegion,env.shortRead,env.shortExit,?_,env.returnHost⟩
    intro long
    have ready := env.dispatch long
    exact ⟨ready.request,
      arch,
      reply,
      ready.region,
      ready.destination,
      ready.room,
      fun id xs h sel => handler_needs reply data.before _ (data.directory id xs h sel),
      ready.loader⟩
  obtain ⟨⟨es,v,run⟩,bound⟩ := RISCV64.discv5_handle_message.equal.termination p base l code d b initial c plaintext 24 entry
  obtain ⟨length,steps,budget⟩ := bound es v run
  exact ⟨entry,es,v,run,
    RISCV64.discv5_handle_message.equal.reference p base l code d b initial c plaintext 24 entry es v run,
    RISCV64.discv5_handle_message.equal.abi p base l code d b initial c plaintext 24 entry es v run,
    RISCV64.discv5_handle_message.equal.memorySafety.2 p base l code d b initial c plaintext 24 entry es v run,
    length,steps,budget,
    RISCV64.discv5_handle_message.equal.effects p base l code d b initial c plaintext 24 entry es v run⟩

end Discv5.HandleMessage.RISCV64
