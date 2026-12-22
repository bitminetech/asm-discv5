import ImportedProofs.Secp256k1Sign.StepLocalTraceRISCV64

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
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)

structure TimerVisit where
  place : Bucket.RISCV64.Placement
  pc : Word
  layout : SendMessage.Layout
  arg : Timers.Input
  calls : Timers.Calls
  allocated : Bool
  code : Word → Prop
  initial : RegisterMachine
  driver : Timers.RISCV64.Driver place pc layout arg calls allocated code initial
  boundary : Timers.RISCV64.Boundary driver
  events : List Timers.RISCV64.Event
  out : RegisterMachine
  run : Timers.RISCV64.Execution driver events out
  settled : Timers.RISCV64.Settlement driver events out
  safe : Timers.RISCV64.RaceFree driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive TimerVisit.Public : TimerVisit → TimerVisit → Prop where
  | related {place pc layout arg calls calls' allocated code initial initial' c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : Timers.RISCV64.Comparable c c') :
      TimerVisit.Public (.mk place pc layout arg calls allocated code initial c bound events out run settled safe)
        (.mk place pc layout arg calls' allocated code initial' c' bound' events' out' run' settled' safe')

theorem TimerVisit.Public.trace {a b : TimerVisit} (h : TimerVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related place pc layout arg calls calls' allocated code initial initial' c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.RISCV64.discv5_timers.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def TimerVisit.atCall (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : CPU) (v : TimerVisit) :=
  v.layout.state = root ∧ v.layout.actions.base = actions ∧
    s.reg 20 = v.layout.scratch.base ∧ v.arg.now = (Discv5.Step.start i es).now ∧
    (Timers.route v.arg v.allocated).filterMap (Timers.Op.action v.arg) = (Discv5.Step.start i es).timers v.arg v.allocated ∧
    v.pc = (tailEntry l base false s).pc ∧
    ∃ site : BranchSite (placed s), TailJump l base false s site v.initial ∧
      t = projection site.layout v.out (tailEntry l base false s)

theorem TimerStage.visit {root actions}
    (h : TimerStage l base root actions i es s t) :
    ∃ v, TimerVisit.atCall l base root actions i es s t v := by
  obtain ⟨site,m,jump,d,i',b,alloc,code,node,queue,scratch,time,p,c,grant,ev,out,run,settled,safe,ops,done⟩ := h
  exact ⟨⟨p,_,d,i',b,alloc,code,_,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,time,ops,rfl,site,jump,done⟩

end Discv5.Step.RISCV64
