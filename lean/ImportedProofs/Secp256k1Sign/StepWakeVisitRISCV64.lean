import ImportedProofs.Secp256k1Sign.StepQueryVisitRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open LeanRV64D
open Discv5.RecordChange.RISCV64 (projection)

structure WakeVisit where
  place : Bucket.RISCV64.Placement
  pc : Word
  capacity : Nat
  initial : RegisterMachine
  out : RegisterMachine
  events : Wakeup.RISCV64.Transcript
  entry : Wakeup.RISCV64.Entry place capacity initial pc
  run : Wakeup.RISCV64.Completed pc initial out events
  result : Wakeup.RISCV64.Result place initial out
  safe : Wakeup.RISCV64.Safe place initial out pc events
  limit : events.length ≤ 554
  first : Wakeup.RISCV64.FirstReturn initial events

structure WakeVisit.Public (a b : WakeVisit) : Prop where
  address : a.pc = b.pc
  same : Wakeup.RISCV64.SamePublic a.place b.place a.initial b.initial

theorem WakeVisit.Public.trace {a b : WakeVisit} (h : WakeVisit.Public a b) :
    a.events = b.events := by
  have entry := b.entry
  have run := b.run
  rw [← h.address] at entry run
  exact _root_.RISCV64.discv5_wakeup.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _
    a.entry entry h.same a.run run

def WakeVisit.atCall (l : LinkLayout) (base root actions : Word)
    (i : Input) (s t : CPU) (v : WakeVisit) :=
  v.capacity = i.capacity ∧
    Wakeup.RISCV64.statePointer v.place v.initial = root ∧
    Action.RISCV64.buffer v.place v.initial = actions ∧
    v.pc = (tailEntry l base true s).pc ∧
    ∃ site : BranchSite (placed s), TailJump l base true s site v.initial ∧
      t = projection site.layout v.out (tailEntry l base true s)

theorem WakeStage.visit {root actions}
    (h : WakeStage l base root actions i s t) :
    ∃ v, WakeVisit.atCall l base root actions i s t v := by
  obtain ⟨site,m,jump,p,entry,node,queue,_,_,out,tr,run,result,safe,limit,first,done⟩ := h
  exact ⟨⟨p,_,i.capacity,_,out,tr,entry,run,result,safe,limit,first⟩,
    rfl,node,queue,rfl,site,jump,done⟩

end Discv5.Step.RISCV64
