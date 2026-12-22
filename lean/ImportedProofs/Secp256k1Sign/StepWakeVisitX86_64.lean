import ImportedProofs.Secp256k1Sign.StepQueryVisitX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}


structure WakeVisit where
  grants : Wakeup.X86_64.Grants
  capacity : Nat
  initial : Cpu
  out : Cpu
  events : Wakeup.X86_64.Transcript
  entry : Wakeup.X86_64.Entry grants capacity initial
  run : Wakeup.X86_64.Completed initial out events
  result : Wakeup.X86_64.Result initial out
  safe : Wakeup.X86_64.Safe grants initial events
  limit : events.length ≤ 352
  first : Wakeup.X86_64.FirstReturn initial events

structure WakeVisit.Public (a b : WakeVisit) : Prop where
  same : Wakeup.X86_64.SamePublic a.initial b.initial

theorem WakeVisit.Public.trace {a b : WakeVisit} (h : WakeVisit.Public a b) :
    a.events = b.events := by

  exact _root_.X86_64.discv5_wakeup.equal.publicTrace _ _ _ _ _ _ _ _ _ _
    a.entry b.entry h.same a.run b.run

def WakeVisit.atCall (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (s t : Cpu) (v : WakeVisit) :=
  v.capacity = i.capacity ∧
    Wakeup.X86_64.statePointer v.initial = root ∧
    Action.X86_64.buffer v.initial = actions ∧
    TailJump l A base true s ∧ v.initial = (tailEntry l base true s) ∧ t = v.out

theorem WakeStage.visit {root actions}
    (h : WakeStage l A base root actions i s t) :
    ∃ v, WakeVisit.atCall l A base root actions i s t v := by
  obtain ⟨jump,g,entry,node,queue,_,_,out,tr,run,result,safe,limit,first,done⟩ := h
  exact ⟨⟨g,i.capacity,_,out,tr,entry,run,result,safe,limit,first⟩,
    rfl,node,queue,jump,rfl,done⟩

end Discv5.Step.X86_64
