import ImportedProofs.Secp256k1Sign.StepTimerVisitRISCV64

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

structure QueryVisit where
  place : Bucket.RISCV64.Placement
  pc : Word
  layout : SendMessage.Layout
  arg : LookupStart.Input
  book : LookupStart.Directory
  message : SendMessage.Input
  code : Word → Prop
  initial : RegisterMachine
  driver : LookupStart.RISCV64.Driver place pc layout arg book message code initial
  boundary : LookupStart.RISCV64.Boundary driver
  events : List LookupStart.RISCV64.Event
  out : RegisterMachine
  run : LookupStart.RISCV64.Execution driver events out
  settled : LookupStart.RISCV64.Settlement driver events out
  safe : LookupStart.RISCV64.RaceFree driver events out

/-- Only public driver inputs and entry conditions are compared. -/
inductive QueryVisit.Public : QueryVisit → QueryVisit → Prop where
  | related {place pc layout arg book book' message message' code initial initial' c c'
      bound bound' events events' out out' run run' settled settled' safe safe'}
      (same : LookupStart.RISCV64.Comparable c c') :
      QueryVisit.Public (.mk place pc layout arg book message code initial c bound events out run settled safe)
        (.mk place pc layout arg book' message' code initial' c' bound' events' out' run' settled' safe')

theorem QueryVisit.Public.trace {a b : QueryVisit} (h : QueryVisit.Public a b) :
    a.events = b.events := by
  cases h with
  | @related place pc layout arg book book' message message' code initial initial' c c' bound bound' events events' out out' run run' settled settled' safe safe' same =>
    exact _root_.RISCV64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _
      bound bound' same _ _ _ _ run run'

def QueryVisit.atCall (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : CPU) (m : RegisterMachine) (target : Vector UInt8 32) (t : CPU) (v : QueryVisit) :=
  v.layout.state = buf.state ∧ v.layout.actions.base = buf.actions ∧
    buf.scratch = v.layout.scratch.base ∧ v.arg.target = queryId target ∧
    v.pc = (invoke l base (.lookup target) s).pc ∧ v.initial = m ∧
    ∃ layout : TranslatedMemory, VirtualState layout m (invoke l base (.lookup target) s) ∧
      t = projection layout v.out (invoke l base (.lookup target) s)

theorem QueryRun.visit {buf target} {m : RegisterMachine}
    (h : QueryRun l base buf s m target t) :
    ∃ v, QueryVisit.atCall l base buf s m target t v := by
  obtain ⟨b,d,book,msg,code,node,queue,scratch,id,layout,p,view,c,grant,ev,out,run,settled,safe,done⟩ := h
  exact ⟨⟨p,_,b,d,book,msg,code,_,c,grant,ev,out,run,settled,safe⟩,
    node,queue,scratch,id,rfl,rfl,layout,view,done⟩

end Discv5.Step.RISCV64
