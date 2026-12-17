import ImportedProofs.Discv5OnPong.Facts

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

open RequestEnd (Writes effect)

theorem Retired.others (h : Retired l i d j m n) (small : k < 32) (ne : k ≠ j) :
    RequestDispatch.marker n l k = RequestDispatch.marker m l k := by
  let z := (record l k).base + 124#64
  have here : (record l k).Contains z := mem_byte (record_inside h.valid small).1
    (show 124 < 152 from by decide)
  have diff : z ≠ (record l j).base + 124 := by
    intro eq
    have there : (record l j).Contains z := eq.symm ▸ mem_byte (record_inside h.valid h.bound).1
      (show 124 < 152 from by decide)
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact record_disjoint h.valid small h.bound lt z ⟨here,there⟩
    · exact record_disjoint h.valid h.bound small gt z ⟨there,here⟩
  have apart (a : Nat) (ha : a < NodeFind.slotCount) (off : Nat) (lo : 106 ≤ off) (hi : off < 109) :
      z ≠ member l a + BitVec.ofNat 64 off := by
    intro eq
    have sub := offset_within (node_inside h.valid ha).1 (by decide : 106+3 ≤ 448) (by decide)
    apply RequestEnd.node_apart h.valid ha ⟨k,small⟩ z
    exact ⟨sub.2 _ (eq.symm ▸ changed_cell h.valid ha lo hi),here⟩
  change n.read8 z = m.read8 z
  rw [h.written z (.inl ((record_inside h.valid small).2 z here)),
    retireStores,List.foldl_cons,effect,if_neg diff]
  cases e : found i j with
  | none => rfl
  | some a =>
    have hk := ((NodeFind.reference_is_first _ _ _).mp e).1
    have a6 : z ≠ member l a+106 := apart a hk 106 (by decide) (by decide)
    have a7 : z ≠ member l a+107 := apart a hk 107 (by decide) (by decide)
    have a8 : z ≠ member l a+108 := apart a hk 108 (by decide) (by decide)
    simp only [List.foldl_cons,List.foldl_nil,effect,if_neg a6,if_neg a7,if_neg a8]

def occupancy (i : Input) (j k : Nat) := if k = j then 0#8 else (i.requests k).marker

theorem Closed.vacant (h : Closed l i d j m n) (old : Supplied l i d m)
    (hit : matched i = some j) :
    RequestStart.vacant (sendLayout l) n = RequestStart.search (occupancy i j) 0 32 := by
  obtain ⟨u,ready,w⟩ := h.details old hit
  have eq (k : Nat) (small : k < 32) : RequestDispatch.marker n (sendLayout l) k = occupancy i j k := by
    change RequestDispatch.marker n l k = _
    unfold occupancy
    split
    · subst k; exact w.free
    · rw [w.others small (by assumption)]
      exact (ready.routing.slots k small).marker
  suffices aux : ∀ r k, k+r ≤ 32 →
      RequestStart.search (RequestDispatch.marker n (sendLayout l)) k r = RequestStart.search (occupancy i j) k r from
    aux 32 0 (by decide)
  intro r
  induction r with
  | zero => intro k _; rfl
  | succ r ih =>
    intro k bound
    rw [RequestStart.search,RequestStart.search,eq k (by omega),ih _ (by omega)]

theorem Publication.state (h : Publication l i d m n) (v : l.Valid d) :
    SameBytes m n l.stateArea := by
  cases h with
  | skipped _ frame => exact ⟨v.state.1,fun q hit => frame q (.inl hit)⟩
  | sent _ _ changed _ => exact changed.state v

theorem Closed.header (h : Closed l i d j m n) (v : l.Valid d) (hit : matched i = some j) :
    n.read64 (l.state+104) = m.read64 (l.state+104) ∧
    n.read64 (l.state+176) = m.read64 (l.state+176) := by
  obtain ⟨u,pub,w⟩ := h.processed
  have retired : Retired l i d j u n := ⟨v,(matched_valid hit).1,w⟩
  have one := pub.state v
  have two := retired.state (by decide : 0+184 ≤ 233136) (by decide) (.inl (by decide))
  have two' : SameBytes u n ⟨l.state,184⟩ := by
    simpa [atOffset,SendMessage.Layout.stateArea] using two
  exact ⟨(two'.word 104 (by simp)).trans (one.word 104 (by exact of_decide_eq_true rfl)),
    (two'.word 176 (by simp)).trans (one.word 176 (by exact of_decide_eq_true rfl))⟩

theorem Closed.packet (h : Closed l i d j m n) (v : l.Valid d) (hit : matched i = some j) (k : Nat) :
    RequestStart.packet (sendLayout l) (ask l k) (after i d) n =
      RequestStart.packet (sendLayout l) (ask l k) (after i d) m := by
  obtain ⟨seq,id⟩ := h.header v hit
  unfold RequestStart.packet RequestStart.message RequestStart.next
  simp only [sendLayout,seq,id]

end Discv5.OnPong
