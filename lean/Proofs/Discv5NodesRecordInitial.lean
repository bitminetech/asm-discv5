import Proofs.Discv5NodesRecordMutation
import Proofs.Discv5NodesRecordSearch

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader)

def rowAt (l : Layout) (m : Reader) : Option Lookup :=
  l.lookupIndex.map fun _ => lookupAt m l.lookup

def usedAt (l : Layout) (m : Reader) := (m.word (l.actions.base+16#64)).toNat

def inputAt (l : Layout) (m : Reader) (request : Request) : Input :=
  ⟨m.table l.workspace.base,request,rowAt l m,l.actions.size,usedAt l m⟩

structure Initial (l : Layout) (m : Reader) (q : Request) : Prop where
  ptr : m.word (l.workspace.base+8#64) = l.state
  queue : m.word (l.workspace.base+16#64) = l.actions.base
  capacity : (m.word l.actions.base).toNat = l.actions.size
  responder : m.node l.request.base = q.responder
  request : RequestAt l m.byte q
  limit : ∀ idx, l.lookupIndex = some idx → peerCount m l.lookup ≤ 16

/-- Before a possible discovery action, only the private workspace and stack
have been written. The context prefix is still the one supplied at entry. -/
def Unchanged (l : Layout) (m n : Reader) : Prop :=
  ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a ∨ l.actions.Contains a → m.byte a = n.byte a

def RoutingFrame (l : Layout) (m n : Reader) : Prop :=
  ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a → ¬LookupWrite l a → m.byte a = n.byte a

variable {l : Layout} {m n o : Reader} {idx : Nat} {q : Request}

theorem Unchanged.trans (h : Unchanged l m n) (k : Unchanged l n o) : Unchanged l m o :=
  fun a hit => (h a hit).trans (k a hit)

theorem Unchanged.routing (h : Unchanged l m n) : RoutingFrame l m n :=
  fun a hit _ => h a (hit.elim Or.inl (fun st => .inr (.inl st)))

theorem DataSame.unchanged (h : DataSame l m n) (v : l.Valid) : Unchanged l m n :=
  fun a hit => h a (hit.elim (fun c => .inl ((Layout.context_inside v).2 a c)) Or.inr)

theorem InputsSame.routing (h : InputsSame l m n) (v : l.Valid) : RoutingFrame l m n :=
  fun a hit _ => h a (hit.elim (fun c => .inl ((Layout.context_inside v).2 a c)) Or.inr)

theorem RowFrame.routing (h : RowFrame l m n) (v : l.Valid) : RoutingFrame l m n :=
  fun a hit => h a (hit.elim (fun c => .inl ((Layout.context_inside v).2 a c)) (fun st => .inr (.inl st)))

theorem RoutingFrame.trans (h : RoutingFrame l m n) (k : RoutingFrame l n o) :
    RoutingFrame l m o := fun a hit miss => (h a hit miss).trans (k a hit miss)

theorem RoutingFrame.table (h : RoutingFrame l m n) (v : l.Valid) (init : Initial l n q) :
    m.word (l.workspace.base+8#64) = l.state ∧ m.node l.selfId.base = (inputAt l n q).table.localId := by
  obtain ⟨ptr,same⟩ := table_preserved (m := m) (n := n) v h init.ptr
  refine ⟨ptr,?_⟩
  have localId := same.localId
  change m.node (m.word (l.workspace.base+8#64)+72#64) = _ at localId
  rw [ptr] at localId
  exact localId

theorem Unchanged.action (h : Unchanged l m n) (v : l.Valid) (init : Initial l n q) :
    m.word (l.workspace.base+16#64) = l.actions.base ∧
    (m.word l.actions.base).toNat = l.actions.size ∧ usedAt l m = usedAt l n := by
  have ctx : m.Same n l.workspace.base 32 :=
    same_region (Layout.context_inside v).1 (fun a hit => h a (.inl hit))
  have queue : m.Same n l.actions.base l.actions.size :=
    same_region v.actionsValid (fun a hit => h a (.inr (.inr hit)))
  have capacity : m.Same n l.actions.base 8 := fun i hi => queue i (by have := v.actionsRoom; omega)
  refine ⟨(ctx.slice 16 8 (by decide)).word.trans init.queue,?_,?_⟩
  · rw [capacity.word,init.capacity]
  · exact congrArg BitVec.toNat (queue.slice 16 8 v.actionsRoom).word

theorem same_lookup (v : l.Valid) (slot : l.lookupIndex = some idx)
    (eq : ∀ a, (l.lookupSlot idx).Contains a → m.byte a = n.byte a)
    (limit : peerCount n l.lookup ≤ 16) :
    lookupAt m l.lookup = lookupAt n l.lookup := by
  obtain ⟨inside,base,_⟩ := Layout.lookup_bounds v slot
  have same := same_region (m := m) (n := n) inside.1 eq
  rw [base] at same
  change m.Same n l.lookup 1848 at same
  have head : m.Same n l.lookup 32 := fun i hi => same i (by change i < 1848; omega)
  unfold lookupAt
  rw [head.node,(same.slice 40 8 (by decide)).word,
    peers_preserved (same.slice 48 1800 (by decide)) limit]

theorem Unchanged.lookup (h : Unchanged l m n) (v : l.Valid) (init : Initial l n q)
    (slot : l.lookupIndex = some idx) : lookupAt m l.lookup = lookupAt n l.lookup :=
  same_lookup v slot (fun a hit => h a (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit))))
    (init.limit idx slot)

theorem lookup_count (h : (lookupAt m l.lookup).active = (lookupAt n l.lookup).active) :
    peerCount m l.lookup = peerCount n l.lookup := by
  rw [← peers_length,← peers_length]
  exact congrArg List.length h

theorem Unchanged.limit (h : Unchanged l m n) (v : l.Valid) (init : Initial l n q)
    (slot : l.lookupIndex = some idx) : peerCount m l.lookup ≤ 16 := by
  rw [lookup_count (l := l) (m := m) (n := n) (congrArg Lookup.active (h.lookup v init slot))]
  exact init.limit idx slot

end Discv5.NodesRecord
