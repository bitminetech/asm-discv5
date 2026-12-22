import ImportedProofs.Secp256k1Sign.StepWakeVisitARM64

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


structure PeerVisit where
  layout : OnAddNode.Layout
  initial : State
  images : OnAddNode.ARM64.Binding
  entry : OnAddNode.ARM64.Entry layout initial images
  access : OnAddNode.ARM64.Interface entry
  history : OnAddNode.ARM64.History
  out : State
  complete : OnAddNode.ARM64.Complete entry history out

def PeerVisit.wrapper (a : PeerVisit) := a.history.wrapper a.layout a.initial

inductive PeerVisit.Public : PeerVisit → PeerVisit → Prop where
  | related {layout s t images e f access access' h h' u w done done'}
      (same : OnAddNode.ARM64.SameInput e f) :
      PeerVisit.Public (.mk layout s images e access h u done)
        (.mk layout t images f access' h' w done')

inductive PeerVisit.Paired : PeerVisit → PeerVisit → Prop where
  | related {layout s t images e f access access' h h' u w done done'}
      (pair : OnAddNode.ARM64.PairedTrace e f h h') :
      PeerVisit.Paired (.mk layout s images e access h u done)
        (.mk layout t images f access' h' w done')

theorem PeerVisit.Public.trace {a b : PeerVisit} (h : PeerVisit.Public a b) :
    PeerVisit.Paired a b ∧ a.wrapper = b.wrapper := by
  cases h with
  | @related layout s t images e f access access' h h' u w done done' same =>
    have pair := (_root_.ARM64.discv5_on_add_node.equal.publicTrace _ _ _ _ e f access access' same).1
      _ _ _ _ done.run done'.run
    exact ⟨.related pair.1,pair.2⟩

def PeerVisit.atCall (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : State) (wire : ByteArray) (t : State) (v : PeerVisit) :=
  v.layout.wire = wire ∧ v.layout.state = buf.state ∧
    buf.scratch = v.layout.workspace.base ∧ buf.event = v.layout.event.base ∧
    v.initial = (invoke l base (.addNode wire) s) ∧ t = v.out

theorem PeerRun.visit {buf wire}
    (h : PeerRun l base buf s wire t) :
    ∃ v, PeerVisit.atCall l base buf s wire t v := by
  obtain ⟨b,arg,node,scratch,ev,images,entry,access,events,out,complete,done⟩ := h
  exact ⟨⟨b,_,images,entry,access,events,out,complete⟩,
    arg,node,scratch,ev,rfl,done⟩

end Discv5.Step.ARM64
