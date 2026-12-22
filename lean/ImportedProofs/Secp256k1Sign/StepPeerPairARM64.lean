import ImportedProofs.Secp256k1Sign.StepQueryPairARM64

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


variable {a b : CallPoint} {size : Nat} {Q : Word → Prop} {wire : ByteArray}

def PeerSetup (P : Word → Prop) (a : CallPoint) (n : Nat)
    (layout : OnAddNode.Layout) :=
  layout.state = a.buffers.state ∧ a.buffers.scratch = layout.workspace.base ∧
    a.buffers.event = layout.event.base ∧
    (∀ q, a.held P n q → ¬OnAddNode.Borrowed layout q)

def PeerPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (wire : ByteArray) (n : Nat) :=
  ∃ (layout : OnAddNode.Layout) (images : OnAddNode.ARM64.Binding),
    layout.wire = wire ∧ PeerSetup P a n layout ∧ PeerSetup Q b n layout ∧
    ∃ (e : OnAddNode.ARM64.Entry layout (invoke l base (.addNode layout.wire) a.caller) images)
      (f : OnAddNode.ARM64.Entry layout (invoke l base (.addNode layout.wire) b.caller) images),
      OnAddNode.ARM64.Interface e ∧ OnAddNode.ARM64.Interface f ∧ OnAddNode.ARM64.SameInput e f

def PeerPair (l : LinkLayout) (base : Word) (a b : CallPoint) (wire : ByteArray)
    (s t : State) :=
  ∃ u v, PeerVisit.atCall l base a.buffers a.caller wire s u ∧
    PeerVisit.atCall l base b.buffers b.caller wire t v ∧
    PeerVisit.Paired u v ∧ u.wrapper = v.wrapper

theorem PeerSetup.respond {layout : OnAddNode.Layout} {images : OnAddNode.ARM64.Binding}
    {e : OnAddNode.ARM64.Entry layout (invoke l base (.addNode layout.wire) a.caller) images}
    (g : PeerSetup P a n layout)
    (entry : Available P l base a (.addNode layout.wire) size n) (h : OnAddNode.ARM64.Interface e) :
    ∃ t events out, Responded P l base a (.addNode layout.wire) n t ∧
      ∃ done : OnAddNode.ARM64.Complete e events out,
        PeerVisit.atCall l base a.buffers a.caller layout.wire t
          ⟨layout,_,images,e,h,events,out,done⟩ := by
  obtain ⟨node,scratch,ptr,apart⟩ := g
  obtain ⟨events,out,done⟩ := OnAddNode.ARM64.complete e
  have frame := done.resume entry.args apart
  refine ⟨_,events,out,⟨?_,frame⟩,done,rfl,node,scratch,ptr,rfl,rfl⟩
  show PeerRun l base a.buffers a.caller layout.wire _
  exact ⟨layout,rfl,node,scratch,ptr,images,e,h,events,out,done,rfl⟩

theorem PeerPublic.pair (same : PeerPublic P Q l base a b wire n)
    (one : Available P l base a (.addNode wire) size n)
    (two : Available Q l base b (.addNode wire) size n) :
    ∃ s t, Responded P l base a (.addNode wire) n s ∧
      Responded Q l base b (.addNode wire) n t ∧ PeerPair l base a b wire s t := by
  obtain ⟨layout,images,rfl,g,k,e,f,h,i',pub⟩ := same
  obtain ⟨s,es,u,x,done,left⟩ := g.respond one h
  obtain ⟨t,fs,v,y,done',right⟩ := k.respond two i'
  refine ⟨s,t,x,y,_,_,left,right,?_⟩
  exact PeerVisit.Public.trace (.related pub)

end Discv5.Step.ARM64
