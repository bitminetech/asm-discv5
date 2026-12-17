import ImportedProofs.Discv5OnNodes.PrevStage
import ImportedProofs.Discv5OnNodes.Fold
import ImportedProofs.Discv5OnNodes.Key

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader)
open Arm64 (Memory)
open LookupAdvance (Unchanged lookup_inside)
open NodesRecord (inputAt lookupView Request)
open PacketEncode (SameBytes)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Word → Prop}
    {m n t : Memory} {a r s : Reader} {j u : Nat} {x : Item}

/-- The reference scan starts at the original request and action header.
    Routing may change between records. Only the local ID participates
    in the record filter and candidate update. -/
def seed (l : Layout) (i : Input) (a : Reader) (m : Memory) : NodesRecord.Input :=
  ⟨a.table l.scratch.base,sought a m l i,activeRow a l i,l.actions.bytes,
    (a.word (l.actions.base+16)).toNat⟩

structure Tracks (l : Layout) (i : Input) (a : Reader) (m : Memory) (j : Nat)
    (r : Reader) (u : Nat) : Prop where
  node : (r.table l.scratch.base).localId = (accumulated (seed l i a m) i.query j).table.localId
  rows : (activeRow r l i).map lookupKeys = (accumulated (seed l i a m) i.query j).lookup.map lookupKeys
  capacity : l.actions.bytes = (accumulated (seed l i a m) i.query j).capacity
  used : u = (accumulated (seed l i a m) i.query j).used

structure Trail (l : Layout) (i : Input) (m n : Memory) (j : Nat) (r : Reader) (u : Nat) : Prop where
  source : Origin l i m n
  staging : PriorStage l i m n j
  routing : ∀ a, Views a m → Sources l i m →
    RoutingAgreement (r.table l.scratch.base)
      (tableBefore (a.table l.scratch.base) (sought a m l i) i.query j)
  tracks : ∀ a, Views a m → Sources l i m → Tracks l i a m j r u

theorem Views.self_eq (v : Views r n) (core : Core n l d) :
    (r.table l.scratch.base).localId = r.node (l.state+72#64) := by
  change r.node (r.word (l.scratch.base+8)+72#64) = _
  rw [v.word,core.state]

theorem Views.self_unchanged (v : Views r n) (w : Views s t)
    (one : Core n l d) {d' : SendMessage.Input} (two : Core t l d')
    (same : SameBytes n t (atOffset l.stateArea 72 32)) :
    (s.table l.scratch.base).localId = (r.table l.scratch.base).localId := by
  rw [v.self_eq one,w.self_eq two]
  apply NodesRecord.id_ext
  intro k fit
  rw [s.network _ _ fit,r.network _ _ fit,v.byte,w.byte]
  exact same.octet k fit

theorem Loop.identity (h : Loop l i d code r n) (w : Views s t)
    (same : Unchanged l n t) :
    (s.table l.scratch.base).localId = (r.table l.scratch.base).localId ∧
      activeRow s l i = activeRow r l i := by
  have v := h.space.valid
  exact ⟨h.views.self_unchanged w h.core (h.keep w same).core
    ((same.state v).inside (SendMessage.offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide))),
    active_keep (fun _ pick => (h.selected.lookup_valid h.routing pick).1)
      h.views w h.sources.limit (fun k => (same.state v).inside (lookup_inside v k))⟩

theorem Trail.keep (h : Trail l i m n j r u) (loop : Loop l i d code r n)
    (w : Views s t) (same : Unchanged l n t) :
    Trail l i m t j s u := by
  obtain ⟨node,row⟩ := loop.identity w same
  refine ⟨h.source.below loop.space.valid loop.selected same,h.staging.keep same,?_,?_⟩
  · intro a v src
    exact (routing_agreement (loop.views.snapshot w loop.space.valid loop.core same)).trans
      (h.routing a v src)
  intro a v src
  have old := h.tracks a v src
  exact ⟨node.trans old.node,(congrArg (Option.map lookupKeys) row).trans old.rows,
    old.capacity,old.used⟩

end Discv5.OnNodes
