import ImportedProofs.Secp256k1Sign.StepChangePairRISCV64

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

variable {a b : CallPoint} {size : Nat} {Q : Word → Prop} {target : Vector UInt8 32}

def QuerySetup (P : Word → Prop) (l : LinkLayout) (base : Word) (a : CallPoint)
    (target : Vector UInt8 32) (n : Nat) (place : Bucket.RISCV64.Placement) (pc : Word)
    (b : SendMessage.Layout) (d : LookupStart.Input)
    (code : Word → Prop) :=
  b.state = a.buffers.state ∧ b.actions.base = a.buffers.actions ∧
    a.buffers.scratch = b.scratch.base ∧ d.target = queryId target ∧
    pc = (invoke l base (.lookup target) a.caller).pc ∧
    ∃ view : TranslatedMemory, VirtualState view a.machine (invoke l base (.lookup target) a.caller) ∧
      (∀ q, a.held P n q → view.observed q → view.backing q = place.physical q) ∧
      (∀ q, a.held P n q → code q)

def QueryPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (target : Vector UInt8 32) (n : Nat) :=
  ∃ (place : Bucket.RISCV64.Placement) (pc : Word) (layout : SendMessage.Layout) (d : LookupStart.Input)
    (code : Word → Prop) (book book' : LookupStart.Directory) (msg msg' : SendMessage.Input),
    QuerySetup P l base a target n place pc layout d code ∧ QuerySetup Q l base b target n place pc layout d code ∧
    ∃ (c : LookupStart.RISCV64.Driver place pc layout d book msg code a.machine)
      (f : LookupStart.RISCV64.Driver place pc layout d book' msg' code b.machine),
      LookupStart.RISCV64.Boundary c ∧ LookupStart.RISCV64.Boundary f ∧ LookupStart.RISCV64.Comparable c f

def QueryPair (l : LinkLayout) (base : Word) (a b : CallPoint) (target : Vector UInt8 32)
    (s t : CPU) :=
  ∃ u v, QueryVisit.atCall l base a.buffers a.caller a.machine target s u ∧
    QueryVisit.atCall l base b.buffers b.caller b.machine target t v ∧ u.events = v.events

theorem QuerySetup.respond {layout : SendMessage.Layout} {d : LookupStart.Input} {code : Word → Prop}
    {place : Bucket.RISCV64.Placement} {pc : Word} {book : LookupStart.Directory} {msg : SendMessage.Input}
    {c : LookupStart.RISCV64.Driver place pc layout d book msg code a.machine}
    (g : QuerySetup P l base a target n place pc layout d code)
    (entry : Available P l base a (.lookup target) size n) (h : LookupStart.RISCV64.Boundary c) :
    ∃ t events out, Responded P l base a (.lookup target) n t ∧
      ∃ (run : LookupStart.RISCV64.Execution c events out)
        (settle : LookupStart.RISCV64.Settlement c events out) (free : LookupStart.RISCV64.RaceFree c events out),
        QueryVisit.atCall l base a.buffers a.caller a.machine target t
          ⟨place,pc,layout,d,book,msg,code,_,c,h,events,out,run,settle,free⟩ := by
  obtain ⟨node,queue,scratch,typed,rfl,view,mapped,mapping,retain⟩ := g
  obtain ⟨ev,out,run,settle,free,frame⟩ := h.step entry.args mapped mapping retain
  refine ⟨_,ev,out,⟨?_,frame⟩,run,settle,free,node,queue,scratch,typed,rfl,rfl,view,mapped,rfl⟩
  show QueryRun l base a.buffers a.caller a.machine target _
  exact ⟨layout,d,book,msg,code,node,queue,scratch,typed,view,place,mapped,c,h,ev,out,run,settle,free,rfl⟩

theorem QueryPublic.pair (same : QueryPublic P Q l base a b target n)
    (one : Available P l base a (.lookup target) size n)
    (two : Available Q l base b (.lookup target) size n) :
    ∃ s t, Responded P l base a (.lookup target) n s ∧
      Responded Q l base b (.lookup target) n t ∧ QueryPair l base a b target s t := by
  obtain ⟨place,pc,layout,d,code,book,book',msg,msg',g,k,c,f,h,i',pub⟩ := same
  obtain ⟨s,es,u,x,run,_,_,left⟩ := g.respond one h
  obtain ⟨t,fs,v,y,run',_,_,right⟩ := k.respond two i'
  exact ⟨s,t,x,y,_,_,left,right,_root_.RISCV64.discv5_lookup_start.equal.publicTrace
    _ _ _ _ _ _ _ _ _ _ _ c f h i' pub es fs u v run run'⟩

end Discv5.Step.RISCV64
