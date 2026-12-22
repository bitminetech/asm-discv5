import ImportedProofs.Secp256k1Sign.StepLocalTraceARM64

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


structure TimerVisit where
  layout : SendMessage.Layout
  arg : Timers.Input
  calls : Timers.Calls
  allocated : Bool
  code : Word → Prop
  initial : State
  driver : Timers.ARM64.Driver layout arg calls allocated code initial
  boundary : Timers.ARM64.Boundary driver
  events : List Timers.ARM64.Event
  out : State
  run : Timers.ARM64.Execution driver events out
  settled : Timers.ARM64.Settlement driver events out
  safe : Timers.ARM64.RaceFree driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive TimerVisit.Public : TimerVisit → TimerVisit → Prop where
  | related {layout arg calls calls' allocated code initial initial' c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : Timers.ARM64.Comparable c c') :
      TimerVisit.Public (.mk layout arg calls allocated code initial c bound events out run settled safe)
        (.mk layout arg calls' allocated code initial' c' bound' events' out' run' settled' safe')

theorem TimerVisit.Public.trace {a b : TimerVisit} (h : TimerVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related layout arg calls calls' allocated code initial initial' c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.ARM64.discv5_timers.equal.publicTrace _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def TimerVisit.atCall (l : LinkLayout) (base root actions : Word)
    (i : Input) (es : List Event) (s t : State) (v : TimerVisit) :=
  v.layout.state = root ∧ v.layout.actions.base = actions ∧
    s.readReg64 (.gpr 22) = v.layout.scratch.base ∧ v.arg.now = (Discv5.Step.start i es).now ∧
    (Timers.route v.arg v.allocated).filterMap (Timers.Op.action v.arg) = (Discv5.Step.start i es).timers v.arg v.allocated ∧
    TailJump l base false s ∧ v.initial = (tailEntry l base false s) ∧ t = v.out

theorem TimerStage.visit {root actions}
    (h : TimerStage l base root actions i es s t) :
    ∃ v, TimerVisit.atCall l base root actions i es s t v := by
  obtain ⟨jump,d,i',b,alloc,code,node,queue,scratch,time,c,grant,ev,out,run,settled,safe,ops,done⟩ := h
  exact ⟨⟨d,i',b,alloc,code,_,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,time,ops,jump,rfl,done⟩

end Discv5.Step.ARM64
