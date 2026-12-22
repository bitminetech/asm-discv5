import ImportedProofs.Secp256k1Sign.StepQueryVisitARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


structure WakeVisit where
  capacity : Nat
  initial : State
  out : State
  events : Wakeup.ARM64.Transcript
  entry : Wakeup.ARM64.Entry capacity initial
  run : Wakeup.ARM64.Completed initial out events
  result : Wakeup.ARM64.Result initial out
  safe : Wakeup.ARM64.Safe initial out events
  limit : events.length ≤ 424
  first : Wakeup.ARM64.FirstReturn initial events

structure WakeVisit.Public (a b : WakeVisit) : Prop where
  extent : a.capacity = b.capacity
  same : Wakeup.ARM64.SamePublic a.initial b.initial

theorem WakeVisit.Public.trace {a b : WakeVisit} (h : WakeVisit.Public a b) :
    a.events = b.events := by
  have entry := b.entry
  rw [← h.extent] at entry
  exact _root_.ARM64.discv5_wakeup.equal.publicTrace _ _ _ _ _ _ _
    a.entry entry h.same a.run b.run

def WakeVisit.atCall (l : LinkLayout) (base root actions : Word)
    (i : Input) (s t : State) (v : WakeVisit) :=
  v.capacity = i.capacity ∧
    Wakeup.ARM64.statePointer v.initial = root ∧
    Action.ARM64.buffer v.initial = actions ∧
    TailJump l base true s ∧ v.initial = (tailEntry l base true s) ∧ t = v.out

theorem WakeStage.visit {root actions}
    (h : WakeStage l base root actions i s t) :
    ∃ v, WakeVisit.atCall l base root actions i s t v := by
  obtain ⟨jump,entry,node,queue,_,_,out,tr,run,result,safe,limit,first,done⟩ := h
  exact ⟨⟨i.capacity,_,out,tr,entry,run,result,safe,limit,first⟩,
    rfl,node,queue,jump,rfl,done⟩

end Discv5.Step.ARM64
