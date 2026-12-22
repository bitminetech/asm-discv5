import ImportedProofs.Secp256k1Sign.StepQueryPairRISCV64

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

variable {a b : CallPoint} {size : Nat} {Q : Word → Prop} {wire : ByteArray}

def PeerSetup (P : Word → Prop) (l : LinkLayout) (base : Word) (a : CallPoint) (n : Nat)
    (place : Bucket.RISCV64.Placement) (pc : Word) (layout : OnAddNode.Layout) :=
  layout.state = a.buffers.state ∧ a.buffers.scratch = layout.workspace.base ∧
    a.buffers.event = layout.event.base ∧
    pc = (invoke l base (.addNode layout.wire) a.caller).pc ∧
    ∃ view : TranslatedMemory, VirtualState view a.machine (invoke l base (.addNode layout.wire) a.caller) ∧
      (∀ q, a.held P n q → view.observed q → ∀ p, view.backing q = place.physical p →
        ¬OnAddNode.Borrowed layout p)

def PeerPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (wire : ByteArray) (n : Nat) :=
  ∃ (place : Bucket.RISCV64.Placement) (pc : Word) (layout : OnAddNode.Layout) (images : ENRDecode.RISCV64.LinkedImage),
    layout.wire = wire ∧ PeerSetup P l base a n place pc layout ∧ PeerSetup Q l base b n place pc layout ∧
    ∃ (e : OnAddNode.RISCV64.Entry layout place pc a.machine images)
      (f : OnAddNode.RISCV64.Entry layout place pc b.machine images),
      OnAddNode.RISCV64.Interface e ∧ OnAddNode.RISCV64.Interface f ∧ OnAddNode.RISCV64.SameInput e f

def PeerPair (l : LinkLayout) (base : Word) (a b : CallPoint) (wire : ByteArray)
    (s t : CPU) :=
  ∃ u v, PeerVisit.atCall l base a.buffers a.caller a.machine wire s u ∧
    PeerVisit.atCall l base b.buffers b.caller b.machine wire t v ∧
    PeerVisit.Paired u v ∧ u.wrapper = v.wrapper

theorem PeerSetup.respond {layout : OnAddNode.Layout} {images : ENRDecode.RISCV64.LinkedImage}
    {place : Bucket.RISCV64.Placement} {pc : Word}
    {e : OnAddNode.RISCV64.Entry layout place pc a.machine images}
    (g : PeerSetup P l base a n place pc layout)
    (entry : Available P l base a (.addNode layout.wire) size n) (h : OnAddNode.RISCV64.Interface e) :
    ∃ t events out, Responded P l base a (.addNode layout.wire) n t ∧
      ∃ done : OnAddNode.RISCV64.Complete e events out,
        PeerVisit.atCall l base a.buffers a.caller a.machine layout.wire t
          ⟨layout,place,pc,_,images,e,h,events,out,done⟩ := by
  obtain ⟨node,scratch,ptr,rfl,view,mapped,apart⟩ := g
  obtain ⟨events,out,done⟩ := OnAddNode.RISCV64.complete e
  have frame := done.resume entry.args mapped apart
  refine ⟨_,events,out,⟨?_,frame⟩,done,rfl,node,scratch,ptr,rfl,rfl,view,mapped,rfl⟩
  show PeerRun l base a.buffers a.caller a.machine layout.wire _
  exact ⟨layout,rfl,node,scratch,ptr,view,place,images,mapped,e,h,events,out,done,rfl⟩

theorem PeerPublic.pair (same : PeerPublic P Q l base a b wire n)
    (one : Available P l base a (.addNode wire) size n)
    (two : Available Q l base b (.addNode wire) size n) :
    ∃ s t, Responded P l base a (.addNode wire) n s ∧
      Responded Q l base b (.addNode wire) n t ∧ PeerPair l base a b wire s t := by
  obtain ⟨place,pc,layout,images,rfl,g,k,e,f,h,i',pub⟩ := same
  obtain ⟨s,es,u,x,done,left⟩ := g.respond one h
  obtain ⟨t,fs,v,y,done',right⟩ := k.respond two i'
  refine ⟨s,t,x,y,_,_,left,right,?_⟩
  exact PeerVisit.Public.trace (.related pub)

end Discv5.Step.RISCV64
