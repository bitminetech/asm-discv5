import ImportedProofs.Secp256k1Sign.StepChangePairX86_64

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


variable {a b : CallPoint} {size : Nat} {Q : Word → Prop} {target : Vector UInt8 32}

def QuerySetup (P : Word → Prop) (a : CallPoint)
    (target : Vector UInt8 32) (n : Nat) (b : SendMessage.Layout) (d : LookupStart.Input)
    (code : Word → Prop) :=
  b.state = a.buffers.state ∧ b.actions.base = a.buffers.actions ∧
    a.buffers.scratch = b.scratch.base ∧ d.target = queryId target ∧
    (∀ q, a.held P n q → code q)

def QueryPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (target : Vector UInt8 32) (n : Nat) :=
  ∃ (layout : SendMessage.Layout) (d : LookupStart.Input)
    (code : Word → Prop) (auth : MsgFinish.X86_64.Authority) (book book' : LookupStart.Directory) (msg msg' : SendMessage.Input),
    QuerySetup P a target n layout d code ∧ QuerySetup Q b target n layout d code ∧
    ∃ (c : LookupStart.X86_64.Driver layout d book msg code (invoke l base (.lookup target) a.caller))
      (f : LookupStart.X86_64.Driver layout d book' msg' code (invoke l base (.lookup target) b.caller)),
      LookupStart.X86_64.Boundary auth c ∧ LookupStart.X86_64.Boundary auth f ∧ LookupStart.X86_64.Comparable c f

def QueryPair (l : LinkLayout) (base : Word) (a b : CallPoint) (target : Vector UInt8 32)
    (s t : Cpu) :=
  ∃ u v, QueryVisit.atCall l base a.buffers a.caller target s u ∧
    QueryVisit.atCall l base b.buffers b.caller target t v ∧ u.events = v.events

theorem QuerySetup.respond {layout : SendMessage.Layout} {d : LookupStart.Input} {code : Word → Prop}
    {auth : MsgFinish.X86_64.Authority} {book : LookupStart.Directory} {msg : SendMessage.Input}
    {c : LookupStart.X86_64.Driver layout d book msg code (invoke l base (.lookup target) a.caller)}
    (g : QuerySetup P a target n layout d code)
    (entry : Available P l A base a (.lookup target) size n) (h : LookupStart.X86_64.Boundary auth c) :
    ∃ t events out, Responded P l A base a (.lookup target) n t ∧
      ∃ (run : LookupStart.X86_64.Execution c events out)
        (settle : LookupStart.X86_64.Settlement auth c events out) (free : LookupStart.X86_64.RaceFree auth c events out),
        QueryVisit.atCall l base a.buffers a.caller target t
          ⟨layout,d,book,msg,code,_,auth,c,h,events,out,run,settle,free⟩ := by
  obtain ⟨node,queue,scratch,typed,retain⟩ := g
  obtain ⟨ev,out,run,settle,free,frame⟩ := h.step entry.args entry.off retain
  refine ⟨_,ev,out,⟨?_,frame⟩,run,settle,free,node,queue,scratch,typed,rfl,rfl⟩
  show QueryRun l base a.buffers a.caller target _
  exact ⟨layout,d,book,msg,code,node,queue,scratch,typed,auth,c,h,ev,out,run,settle,free,rfl⟩

theorem QueryPublic.pair (same : QueryPublic P Q l base a b target n)
    (one : Available P l A base a (.lookup target) size n)
    (two : Available Q l A base b (.lookup target) size n) :
    ∃ s t, Responded P l A base a (.lookup target) n s ∧
      Responded Q l A base b (.lookup target) n t ∧ QueryPair l base a b target s t := by
  obtain ⟨layout,d,code,auth,book,book',msg,msg',g,k,c,f,h,i',pub⟩ := same
  obtain ⟨s,es,u,x,run,_,_,left⟩ := g.respond one h
  obtain ⟨t,fs,v,y,run',_,_,right⟩ := k.respond two i'
  exact ⟨s,t,x,y,_,_,left,right,_root_.X86_64.discv5_lookup_start.equal.publicTrace
    _ _ _ _ _ _ _ _ _ _ c f h i' pub es fs u v run run'⟩

end Discv5.Step.X86_64
