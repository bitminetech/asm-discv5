import ImportedProofs.Secp256k1Sign.StepTimerVisitX86_64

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


structure QueryVisit where
  layout : SendMessage.Layout
  arg : LookupStart.Input
  book : LookupStart.Directory
  message : SendMessage.Input
  code : Word → Prop
  initial : Cpu
  auth : MsgFinish.X86_64.Authority
  driver : LookupStart.X86_64.Driver layout arg book message code initial
  boundary : LookupStart.X86_64.Boundary auth driver
  events : List LookupStart.X86_64.Event
  out : Cpu
  run : LookupStart.X86_64.Execution driver events out
  settled : LookupStart.X86_64.Settlement auth driver events out
  safe : LookupStart.X86_64.RaceFree auth driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive QueryVisit.Public : QueryVisit → QueryVisit → Prop where
  | related {layout arg book book' message message' code initial initial' auth c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : LookupStart.X86_64.Comparable c c') :
      QueryVisit.Public (.mk layout arg book message code initial auth c bound events out run settled safe)
        (.mk layout arg book' message' code initial' auth c' bound' events' out' run' settled' safe')

theorem QueryVisit.Public.trace {a b : QueryVisit} (h : QueryVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related layout arg book book' message message' code initial initial' auth c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.X86_64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def QueryVisit.atCall (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : Cpu) (target : Vector UInt8 32) (t : Cpu) (v : QueryVisit) :=
  v.layout.state = buf.state ∧ v.layout.actions.base = buf.actions ∧
    buf.scratch = v.layout.scratch.base ∧ v.arg.target = queryId target ∧
    v.initial = (invoke l base (.lookup target) s) ∧ t = v.out

theorem QueryRun.visit {buf target}
    (h : QueryRun l base buf s target t) :
    ∃ v, QueryVisit.atCall l base buf s target t v := by
  obtain ⟨b,d,book,msg,code,node,queue,scratch,id,auth,c,grant,ev,out,run,settled,safe,done⟩ := h
  exact ⟨⟨b,d,book,msg,code,_,auth,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,id,rfl,done⟩

end Discv5.Step.X86_64
