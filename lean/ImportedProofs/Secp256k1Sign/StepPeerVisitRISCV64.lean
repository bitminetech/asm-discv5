import ImportedProofs.Secp256k1Sign.StepWakeVisitRISCV64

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

structure PeerVisit where
  layout : OnAddNode.Layout
  place : Bucket.RISCV64.Placement
  pc : Word
  initial : RegisterMachine
  images : ENRDecode.RISCV64.LinkedImage
  entry : OnAddNode.RISCV64.Entry layout place pc initial images
  access : OnAddNode.RISCV64.Interface entry
  history : OnAddNode.RISCV64.History
  out : RegisterMachine
  complete : OnAddNode.RISCV64.Complete entry history out

def PeerVisit.wrapper (a : PeerVisit) := a.history.wrapper a.layout a.initial a.pc

inductive PeerVisit.Public : PeerVisit → PeerVisit → Prop where
  | related {layout place pc s t images e f access access' h h' u w done done'}
      (same : OnAddNode.RISCV64.SameInput e f) :
      PeerVisit.Public (.mk layout place pc s images e access h u done)
        (.mk layout place pc t images f access' h' w done')

inductive PeerVisit.Paired : PeerVisit → PeerVisit → Prop where
  | related {layout place pc s t images e f access access' h h' u w done done'}
      (pair : OnAddNode.RISCV64.PairedTrace e f h h') :
      PeerVisit.Paired (.mk layout place pc s images e access h u done)
        (.mk layout place pc t images f access' h' w done')

theorem PeerVisit.Public.trace {a b : PeerVisit} (h : PeerVisit.Public a b) :
    PeerVisit.Paired a b ∧ a.wrapper = b.wrapper := by
  cases h with
  | @related layout place pc s t images e f access access' h h' u w done done' same =>
    have pair := (_root_.RISCV64.discv5_on_add_node.equal.publicTrace _ _ _ _ _ _ e f access access' same).1
      _ _ _ _ done.run done'.run
    exact ⟨.related pair.1,pair.2⟩

def PeerVisit.atCall (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : CPU) (m : RegisterMachine) (wire : ByteArray) (t : CPU) (v : PeerVisit) :=
  v.layout.wire = wire ∧ v.layout.state = buf.state ∧
    buf.scratch = v.layout.workspace.base ∧ buf.event = v.layout.event.base ∧
    v.pc = (invoke l base (.addNode wire) s).pc ∧ v.initial = m ∧
    ∃ view : TranslatedMemory, VirtualState view m (invoke l base (.addNode wire) s) ∧
      t = projection view v.out (invoke l base (.addNode wire) s)

theorem PeerRun.visit {buf wire} {m : RegisterMachine}
    (h : PeerRun l base buf s m wire t) :
    ∃ v, PeerVisit.atCall l base buf s m wire t v := by
  obtain ⟨b,arg,node,scratch,ev,view,p,images,virt,entry,access,events,out,complete,done⟩ := h
  exact ⟨⟨b,p,_,_,images,entry,access,events,out,complete⟩,
    arg,node,scratch,ev,rfl,rfl,view,virt,done⟩

end Discv5.Step.RISCV64
