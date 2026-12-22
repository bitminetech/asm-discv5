import ImportedProofs.Secp256k1Sign.StepLocalTraceX86_64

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


structure TimerVisit where
  layout : SendMessage.Layout
  arg : Timers.Input
  calls : Timers.Calls
  allocated : Bool
  code : Word → Prop
  initial : Cpu
  auth : MsgFinish.X86_64.Authority
  driver : Timers.X86_64.Driver layout arg calls allocated code initial
  boundary : Timers.X86_64.Boundary auth driver
  events : List Timers.X86_64.Event
  out : Cpu
  run : Timers.X86_64.Execution driver events out
  settled : Timers.X86_64.Settlement auth driver events out
  safe : Timers.X86_64.RaceFree auth driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive TimerVisit.Public : TimerVisit → TimerVisit → Prop where
  | related {layout arg calls calls' allocated code initial initial' auth c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : Timers.X86_64.Comparable c c') :
      TimerVisit.Public (.mk layout arg calls allocated code initial auth c bound events out run settled safe)
        (.mk layout arg calls' allocated code initial' auth c' bound' events' out' run' settled' safe')

theorem TimerVisit.Public.trace {a b : TimerVisit} (h : TimerVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related layout arg calls calls' allocated code initial initial' auth c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.X86_64.discv5_timers.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def TimerVisit.atCall (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root actions : Word)
    (i : Input) (es : List Event) (s t : Cpu) (v : TimerVisit) :=
  v.layout.state = root ∧ v.layout.actions.base = actions ∧
    s.regs.r13 = v.layout.scratch.base ∧ v.arg.now = (Discv5.Step.start i es).now ∧
    (Timers.route v.arg v.allocated).filterMap (Timers.Op.action v.arg) = (Discv5.Step.start i es).timers v.arg v.allocated ∧
    TailJump l A base false s ∧ v.initial = (tailEntry l base false s) ∧ t = v.out

theorem TimerStage.visit {root actions}
    (h : TimerStage l A base root actions i es s t) :
    ∃ v, TimerVisit.atCall l A base root actions i es s t v := by
  obtain ⟨jump,d,i',b,alloc,code,node,queue,scratch,time,auth,c,grant,ev,out,run,settled,safe,ops,done⟩ := h
  exact ⟨⟨d,i',b,alloc,code,_,auth,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,time,ops,jump,rfl,done⟩

end Discv5.Step.X86_64
