import ImportedProofs.Discv5RequestEnd.Domain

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

open LookupStart (reserve)
variable {r : Fin 32}

theorem Request.keep (req : Request i m)
    (same : ∀ a < 152, a ≠ 124 →
      n.read8 (i.request+BitVec.ofNat 64 a) = m.read8 (i.request+BitVec.ofNat 64 a)) :
    Request i n :=
  ⟨fun a small => (same a (by omega) (by omega)).trans (req.id a small),
    (same 126 (by decide) (by decide)).trans req.purpose,
    fun h => (same 127 (by decide) (by decide)).trans (req.index h)⟩

theorem Request.stable (req : Request i m) (layout : LayoutAt l i d r)
    (same : SameBytes m n (record l r.val)) : Request i n := by
  apply req.keep
  intro a ha _
  rw [layout.req]
  exact same.octet a ha

theorem Before.keep (h : Before l i book d code r m) (same : Unchanged l m n) :
    Before l i book d code r n := by
  have v := h.space.valid
  have bytes := same.state v
  have pre : Within (SendMessage.workPrefix l) l.scratch := h.space.scratch_inside (by decide) (by decide)
  have stable : Protected l m n :=
    ⟨⟨pre.1,fun q b => same q (.inr (.inl (pre.2 q b)))⟩,
      ⟨v.actions.1,fun q b => same q (.inr (.inr b))⟩,fun q b _ _ => same q (.inl b)⟩
  refine ⟨h.layout,h.space,stable.core v h.data,
    h.request.stable h.layout (bytes.inside (record_inside v r.isLt)),
    fun purpose => (h.table purpose).keep h.layout.nodes
      (fun _ a => bytes.inside (node_inside v a)),
    fun purpose => (h.lookup purpose).keep (bytes.inside (lookup_inside v _)),h.sorted,?_⟩
  intro a
  rw [marker_same (bytes.inside (record_inside v a.isLt))]
  exact h.free a

theorem Released.keep (h : Released l i book d code r m) (same : Unchanged l m n) :
    Released l i book d code r n := by
  have v := h.state.space.valid
  have bytes := same.state v
  exact ⟨h.layout,same.next h.state,
    h.request.stable h.layout (bytes.inside (record_inside v r.isLt)),
    fun purpose => (h.table purpose).keep h.layout.nodes
      (fun _ a => bytes.inside (node_inside v a)),
    fun purpose => (h.lookup purpose).keep (bytes.inside (lookup_inside v _))⟩

def Clear (l : Layout) (code : Address → Prop) (i : Input) (m n : Memory) :=
  RequestDispatch.Store l code m n (i.request+124) 1 0

theorem Before.release (h : Before l i book d code r m) (write : Clear l (reserve l code) i m n) :
    Released l i book d code r n := by
  have v := h.space.valid
  have area := record_inside v r.isLt
  have sub : Within (atOffset (record l r.val) 124 1) (record l r.val) :=
    offset_within area.1 (by change 124+1 ≤ 152; decide) (by decide)
  have change : Edit l (reserve l code) (record l r.val) m n := by
    unfold Clear at write
    rw [h.layout.req] at write
    exact (write.edit sub.1).enlarge sub
  have stable := change.protected h.space (inside_table v r.isLt)
  refine ⟨h.layout,⟨h.space,stable.core v h.data,h.sorted,?_⟩,h.request.keep ?_,?_,?_⟩
  · intro a
    rw [h.free]
    by_cases eq : a = r
    · subst a
      have zero := RequestDispatch.Store.octet write
      rw [h.layout.req] at zero
      exact iff_of_true (.inl rfl) zero
    · rw [marker_same (change.other h.space eq),or_iff_right eq]
  · intro a bound ne
    apply write.outside
    · rw [h.layout.req]
      exact (h.space.data (.inl (area.2 _ (mem_byte area.1 bound)))).1
    · intro b small
      have z : b = 0 := by omega
      subst b
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
      intro eq
      have cancel := congrArg (fun q => q - i.request) eq
      dsimp only at cancel
      rw [BitVec.add_comm i.request,BitVec.add_sub_cancel,BitVec.add_comm i.request,
        BitVec.add_sub_cancel] at cancel
      have val := congrArg BitVec.toNat cancel
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
      change a = 124 at val
      exact ne val
  · intro purpose
    exact (h.table purpose).keep h.layout.nodes fun _ bound =>
      change.field h.space (node_inside v bound) (node_apart v bound r)
  · intro purpose
    exact (h.lookup purpose).keep (change.field h.space (lookup_inside v _) (lookup_apart v _ r))

end Discv5.RequestEnd
