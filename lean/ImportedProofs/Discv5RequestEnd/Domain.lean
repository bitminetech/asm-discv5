import ImportedProofs.Discv5RequestEnd.Mark
import ImportedProofs.Discv5LookupStart.Space

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

open LookupStart (borrow reserve own top Bounds)
open LookupAdvance (Free)

def nodeAreaAt (l : Layout) (a : Nat) := atOffset l.stateArea (2096+448*a) 448

theorem node_inside (v : l.Valid d) {a : Nat} (small : a < NodeFind.slotCount) :
    Within (nodeAreaAt l a) l.stateArea := by
  change a < 442 at small
  exact offset_within v.state.1 (by change 2096+448*a+448 ≤ 245392; omega) (by decide)

theorem node_address (h : i.nodes = l.state+2096) (a : Nat) :
    (nodeAreaAt l a).base = peerBase i a := by
  change l.state + BitVec.ofNat 64 (2096+448*a) = i.nodes + BitVec.ofNat 64 (448*a)
  rw [h,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem node_apart (v : l.Valid d) {a : Nat} (small : a < NodeFind.slotCount) (r : Fin 32) :
    (nodeAreaAt l a).Disjoint (record l r.val) := by
  change a < 442 at small
  have len : l.stateArea.bytes = 245392 := rfl
  exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)

theorem lookup_apart (v : l.Valid d) (k : Fin 4) (r : Fin 32) :
    (lookupArea l k).Disjoint (record l r.val) := by
  have len : l.stateArea.bytes = 245392 := rfl
  exact SendMessage.disjoint_flip
    (offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide))

structure NodeAt (m : Memory) (q : Address) (p : Peer) : Prop where
  id : ∀ b < 32, m.read8 (q+BitVec.ofNat 64 b) = p.identifier b
  marker : m.read8 (q+104) = p.marker
  bucket : m.read8 (q+105) = p.bucket
  live : m.read8 (q+106) = p.live
  failures : m.read8 (q+107) = p.failures
  added : m.read64 (q+120) = p.added

def Table (i : Input) (m : Memory) :=
  ∀ a < NodeFind.slotCount, NodeAt m (peerBase i a) (i.peers a)

theorem Table.keep (data : Table i m) (base : i.nodes = l.state+2096)
    (same : ∀ a < NodeFind.slotCount, SameBytes m n (nodeAreaAt l a)) : Table i n := by
  intro a ha
  have h := same a ha
  have d := data a ha
  rw [← node_address base] at d ⊢
  exact ⟨fun b hb => (h.octet b (by change b < 448; omega)).trans (d.id b hb),
    (h.octet 104 (by change 104 < 448; decide)).trans d.marker,(h.octet 105 (by change 105 < 448; decide)).trans d.bucket,
    (h.octet 106 (by change 106 < 448; decide)).trans d.live,(h.octet 107 (by change 107 < 448; decide)).trans d.failures,
    (h.word 120 (by change 120+8 ≤ 448; decide)).trans d.added⟩

structure Request (i : Input) (m : Memory) : Prop where
  id : ∀ b < 32, m.read8 (i.request+BitVec.ofNat 64 b) = i.id b
  purpose : m.read8 (i.request+126) = i.purpose
  index : i.purpose = 1 → m.read8 (i.request+127) = BitVec.ofNat 8 i.lookup.lookup.val

structure LookupAt (l : Layout) (i : Input) (book : Peers) (m : Memory) : Prop where
  flag : m.read64 ((lookupArea l i.lookup.lookup).base+32) = i.lookup.active
  live : i.lookup.active ≠ 0 → Remaining l i.lookup book 0 m

theorem LookupAt.keep (h : LookupAt l i book m) (same : SameBytes m n (lookupArea l i.lookup.lookup)) :
    LookupAt l i book n :=
  ⟨(same.word 32 (by change 32+8 ≤ 1848; decide)).trans h.flag,fun live => (h.live live).keep same⟩

structure LayoutAt (l : Layout) (i : Input) (d : SendMessage.Input) (r : Fin 32) : Prop where
  req : i.request = (record l r.val).base
  nodes : i.nodes = l.state+2096
  lookup : i.lookupBase = (lookupArea l i.lookup.lookup).base
  clock : d.now = i.now
  capacity : d.capacity = i.lookup.capacity
  used : d.used = i.lookup.used
  valid : i.purpose = 1 → i.lookup.active ≠ 0 → i.lookup.Valid

/-- The free list is ordered by slot and includes the request being retired. -/
structure Before (l : Layout) (i : Input) (book : Peers) (d : SendMessage.Input)
    (code : Address → Prop) (r : Fin 32) (m : Memory) : Prop where
  layout : LayoutAt l i d r
  space : Space l d (reserve l code)
  data : Core m l d
  request : Request i m
  table : i.purpose = 2 → Table i m
  lookup : i.purpose = 1 → LookupAt l i book m
  sorted : i.lookup.free.Pairwise (fun p q => p.val < q.val)
  free : ∀ a : Fin 32, a ∈ i.lookup.free ↔ a = r ∨ marker m l a.val = 0

structure Released (l : Layout) (i : Input) (book : Peers) (d : SendMessage.Input)
    (code : Address → Prop) (r : Fin 32) (m : Memory) : Prop where
  layout : LayoutAt l i d r
  state : StateAt l d (reserve l code) i.lookup.free m
  request : Request i m
  table : i.purpose = 2 → Table i m
  lookup : i.purpose = 1 → LookupAt l i book m

end Discv5.RequestEnd
