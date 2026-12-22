import ImportedProofs.Secp256k1Sign.StepQueryPairX86_64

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


variable {a b : CallPoint} {size : Nat} {Q : Word → Prop} {wire : ByteArray}

def PeerSetup (P : Word → Prop) (a : CallPoint) (n : Nat)
    (layout : OnAddNode.Layout) :=
  layout.state = a.buffers.state ∧ a.buffers.scratch = layout.workspace.base ∧
    a.buffers.event = layout.event.base ∧
    (∀ q, a.held P n q → ¬OnAddNode.Borrowed layout q)

def PeerPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (wire : ByteArray) (n : Nat) :=
  ∃ (layout : OnAddNode.Layout) (images : ENRDecode.X86_64.LinkLayout),
    layout.wire = wire ∧ PeerSetup P a n layout ∧ PeerSetup Q b n layout ∧
    ∃ (e : OnAddNode.X86_64.Entry layout (invoke l base (.addNode layout.wire) a.caller) images)
      (f : OnAddNode.X86_64.Entry layout (invoke l base (.addNode layout.wire) b.caller) images),
      OnAddNode.X86_64.Interface e ∧ OnAddNode.X86_64.Interface f ∧ OnAddNode.X86_64.SameInput e f

def PeerPair (l : LinkLayout) (base : Word) (a b : CallPoint) (wire : ByteArray)
    (s t : Cpu) :=
  ∃ u v, PeerVisit.atCall l base a.buffers a.caller wire s u ∧
    PeerVisit.atCall l base b.buffers b.caller wire t v ∧
    PeerVisit.Paired u v ∧ u.wrapper = v.wrapper

theorem PeerSetup.respond {layout : OnAddNode.Layout} {images : ENRDecode.X86_64.LinkLayout}
    {e : OnAddNode.X86_64.Entry layout (invoke l base (.addNode layout.wire) a.caller) images}
    (g : PeerSetup P a n layout)
    (entry : Available P l A base a (.addNode layout.wire) size n) (h : OnAddNode.X86_64.Interface e) :
    ∃ t events out, Responded P l A base a (.addNode layout.wire) n t ∧
      ∃ done : OnAddNode.X86_64.Complete e events out,
        PeerVisit.atCall l base a.buffers a.caller layout.wire t
          ⟨layout,_,images,e,h,events,out,done⟩ := by
  obtain ⟨node,scratch,ptr,apart⟩ := g
  obtain ⟨events,out,done⟩ := OnAddNode.X86_64.complete e
  have frame := done.resume entry.args entry.off apart
  refine ⟨_,events,out,⟨?_,frame⟩,done,rfl,node,scratch,ptr,rfl,rfl⟩
  show PeerRun l base a.buffers a.caller layout.wire _
  exact ⟨layout,rfl,node,scratch,ptr,images,e,h,events,out,done,rfl⟩

theorem PeerPublic.pair (same : PeerPublic P Q l base a b wire n)
    (one : Available P l A base a (.addNode wire) size n)
    (two : Available Q l A base b (.addNode wire) size n) :
    ∃ s t, Responded P l A base a (.addNode wire) n s ∧
      Responded Q l A base b (.addNode wire) n t ∧ PeerPair l base a b wire s t := by
  obtain ⟨layout,images,rfl,g,k,e,f,h,i',pub⟩ := same
  obtain ⟨s,es,u,x,done,left⟩ := g.respond one h
  obtain ⟨t,fs,v,y,done',right⟩ := k.respond two i'
  refine ⟨s,t,x,y,_,_,left,right,?_⟩
  exact PeerVisit.Public.trace (.related pub)

end Discv5.Step.X86_64
