import ImportedProofs.Discv5RequestEnd.Find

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
open SendMessage (workPrefix work_field)
variable {a off width : Nat} {r : Fin 32}

structure Routing (l : Layout) (i : Input) (m : Memory) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  clock : m.read64 (l.scratch.base+24) = i.now
  marker : ∀ b < NodeFind.slotCount, m.read8 (peerBase i b+104) = (i.peers b).marker
  bucket : ∀ b < NodeFind.slotCount, m.read8 (peerBase i b+105) = (i.peers b).bucket
  live : ∀ b < NodeFind.slotCount, m.read8 (peerBase i b+106) = (i.peers b).live
  added : ∀ b < NodeFind.slotCount, m.read64 (peerBase i b+120) = (i.peers b).added

theorem Released.routing (h : Released l i book d code r m) (purpose : i.purpose = 2) :
    Routing l i m :=
  ⟨h.state.data.state,h.state.data.now.trans h.layout.clock,
    fun b hb => (h.table purpose b hb).marker,fun b hb => (h.table purpose b hb).bucket,
    fun b hb => (h.table purpose b hb).live,fun b hb => (h.table purpose b hb).added⟩

def field (l : Layout) (a off width : Nat) := atOffset (nodeAreaAt l a) off width

theorem field_base (base : i.nodes = l.state+2096) (a off width : Nat) :
    (field l a off width).base = peerBase i a + BitVec.ofNat 64 off := by
  unfold field atOffset
  rw [node_address base]

theorem field_inside (v : l.Valid d) (small : a < NodeFind.slotCount)
    (size : off+width ≤ 448) (positive : 0 < width) :
    Within (field l a off width) l.stateArea :=
  (offset_within (node_inside v small).1 size positive).trans (node_inside v small)

theorem fields_apart {b start len : Nat} (v : l.Valid d)
    (small : a < NodeFind.slotCount) (fit : b < NodeFind.slotCount)
    (left : off+width ≤ 448) (right : start+len ≤ 448)
    (nw : 0 < width) (nl : 0 < len) (gap : off+width ≤ start ∨ start+len ≤ off) :
    (field l a off width).Disjoint (field l b start len) := by
  by_cases eq : a = b
  · subst b
    have area := (node_inside v small).1
    rcases gap with h|h
    · exact offsets_apart area h right nw nl
    · exact SendMessage.disjoint_flip (offsets_apart area h left nl nw)
  have bound : l.stateArea.bytes = 245392 := rfl
  have x : a < 442 := small
  have y : b < 442 := fit
  have apart : (nodeAreaAt l a).Disjoint (nodeAreaAt l b) := by
    rcases Nat.lt_or_gt_of_ne eq with lt|gt
    · exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
    · exact SendMessage.disjoint_flip (offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide))
  exact fun q h => apart q ⟨(offset_within (node_inside v small).1 left nw).2 q h.1,
    (offset_within (node_inside v fit).1 right nl).2 q h.2⟩

theorem Routing.keep (data : Routing l i m) (base : i.nodes = l.state+2096)
    (work : SameBytes m n (workPrefix l))
    (same : ∀ b < NodeFind.slotCount,
      SameBytes m n (field l b 104 3) ∧ SameBytes m n (field l b 120 8)) :
    Routing l i n := by
  have oct (b : Nat) (hb : b < NodeFind.slotCount) (k : Nat) (hk : k < 3) :=
    (same b hb).1.octet k hk
  simp only [field_base base,BitVec.add_assoc,← BitVec.ofNat_add] at oct
  have word (k : Nat) (fit : k+8 ≤ 208) :=
    (work_field work fit).first (Nat.le_refl 8)
  refine ⟨(word 8 (by decide)).trans data.state,(word 24 (by decide)).trans data.clock,
    fun b hb => (oct b hb 0 (by decide)).trans (data.marker b hb),
    fun b hb => (oct b hb 1 (by decide)).trans (data.bucket b hb),
    fun b hb => (oct b hb 2 (by decide)).trans (data.live b hb),?_⟩
  intro b hb
  have eq := (same b hb).2.first (Nat.le_refl 8)
  rw [field_base base] at eq
  exact eq.trans (data.added b hb)

theorem Routing.same (data : Routing l i m) (base : i.nodes = l.state+2096)
    (g : Space l d code) (same : Unchanged l m n) : Routing l i n := by
  have pre : Within (workPrefix l) l.scratch := g.scratch_inside (by decide) (by decide)
  have st := same.state g.valid
  exact data.keep base ⟨pre.1,fun q h => same q (.inr (.inl (pre.2 q h)))⟩
    fun _ fit => ⟨st.inside (field_inside g.valid fit (by decide) (by decide)),
      st.inside (field_inside g.valid fit (by decide) (by decide))⟩

theorem Routing.update (data : Routing l i m) (base : i.nodes = l.state+2096)
    (g : Space l d code) (small : a < NodeFind.slotCount)
    (size : off+width ≤ 448) (positive : 0 < width)
    (low : 107 ≤ off) (gap : off+width ≤ 120 ∨ 128 ≤ off)
    (edit : Edit l code (field l a off width) m n) : Routing l i n := by
  have sub := field_inside g.valid small size positive
  apply data.keep base
  · have pre : Within (workPrefix l) l.scratch := g.scratch_inside (by decide) (by decide)
    refine ⟨pre.1,?_⟩
    intro q b
    have d := g.data (.inr (.inl (pre.2 q b)))
    exact edit q d.1 d.2.2 fun e => g.valid.stateScratch q ⟨sub.2 q e,pre.2 q b⟩
  · intro b fit
    exact ⟨edit.field g (field_inside g.valid fit (by decide) (by decide))
      (fields_apart g.valid fit small (by decide) size (by decide) positive (by omega)),
      edit.field g (field_inside g.valid fit (by decide) (by decide))
      (fields_apart g.valid fit small (by decide) size (by decide) positive (by omega))⟩

end Discv5.RequestEnd
