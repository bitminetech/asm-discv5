import ImportedProofs.Secp256k1Sign.StepTimerVisitARM64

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


structure QueryVisit where
  layout : SendMessage.Layout
  arg : LookupStart.Input
  book : LookupStart.Directory
  message : SendMessage.Input
  code : Word → Prop
  initial : State
  driver : LookupStart.ARM64.Driver layout arg book message code initial
  boundary : LookupStart.ARM64.Boundary driver
  events : List LookupStart.ARM64.Event
  out : State
  run : LookupStart.ARM64.Execution driver events out
  settled : LookupStart.ARM64.Settlement driver events out
  safe : LookupStart.ARM64.RaceFree driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive QueryVisit.Public : QueryVisit → QueryVisit → Prop where
  | related {layout arg book book' message message' code initial initial' c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : LookupStart.ARM64.Comparable c c') :
      QueryVisit.Public (.mk layout arg book message code initial c bound events out run settled safe)
        (.mk layout arg book' message' code initial' c' bound' events' out' run' settled' safe')

theorem QueryVisit.Public.trace {a b : QueryVisit} (h : QueryVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related layout arg book book' message message' code initial initial' c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.ARM64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def QueryVisit.atCall (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : State) (target : Vector UInt8 32) (t : State) (v : QueryVisit) :=
  v.layout.state = buf.state ∧ v.layout.actions.base = buf.actions ∧
    buf.scratch = v.layout.scratch.base ∧ v.arg.target = queryId target ∧
    v.initial = (invoke l base (.lookup target) s) ∧ t = v.out

theorem QueryRun.visit {buf target}
    (h : QueryRun l base buf s target t) :
    ∃ v, QueryVisit.atCall l base buf s target t v := by
  obtain ⟨b,d,book,msg,code,node,queue,scratch,id,c,grant,ev,out,run,settled,safe,done⟩ := h
  exact ⟨⟨b,d,book,msg,code,_,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,id,rfl,done⟩

end Discv5.Step.ARM64
