import ImportedProofs.Discv5LookupStart.Prepare

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open LookupAdvance (outer)
open Reply (upper)

def Setup (l : Layout) (code : Address → Prop) (s u : Memory) :=
  ∀ q, borrow l code q ∨ Reply.Data l q → u.read8 q = s.read8 q

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m u t : Memory} {src q : Address} {code : Address → Prop} {k : Fin 4} {n : Nat}

theorem Setup.same (h : Setup l code m u) : LookupAdvance.Unchanged l m u :=
  fun a b => h a (.inr b)

theorem Setup.scanned (h : Setup l code m u) (s : Scanned l i book d (reserve l code) k n m) :
    Scanned l i book d (reserve l code) k n u := by
  have v := s.state.space.valid
  have eq := (h.same.state v).inside (lookup_inside v k)
  have dst : Identified u (lookupArea l k).base i.target :=
    fun j hj => (eq.octet j (by change j < 1848; omega)).trans (s.target j hj)
  refine ⟨s.hit,h.same.next s.state,s.table.same v h.same,dst,
    (eq.word 32 (by change 32+8 ≤ 1848; decide)).trans s.live,
    (eq.word 40 (by change 40+8 ≤ 1848; decide)).trans s.found,
    (eq.word 48 (by change 48+8 ≤ 1848; decide)).trans s.entries.size,?_⟩
  intro r c hit
  have bound : r < 16 := by
    have b := (List.getElem?_eq_some_iff.mp hit).choose
    have small := (seededPrefix_seeded i n).1
    omega
  let j : Fin 16 := ⟨r,bound⟩
  obtain ⟨raw,flag⟩ := s.entries.slots r c hit
  have same := eq.inside (LookupAdvance.node_in j eq.1)
  have st := eq.inside (LookupAdvance.flag_in j eq.1)
  have base : (LookupAdvance.nodeArea l k j).base = slotBase l k r :=
    (LookupAdvance.node_base _ _ _).trans (slot_base l k j).symm
  have state := st.first (by change 8 ≤ 8; decide)
  rw [LookupAdvance.flag_base,← slot_base] at state
  refine ⟨⟨?_,?_⟩,state.trans flag⟩
  · intro a ha
    have read := same.octet a (by change a < 104; omega)
    rw [base] at read
    exact read.trans (raw.id a ha)
  · rw [raw.rest,tailBytes,tailBytes]
    apply List.map_congr_left
    intro a ha
    have b := List.mem_range.mp ha
    have read := same.octet (32+a) (by change 32+a < 104; omega)
    rw [base,BitVec.ofNat_add,← BitVec.add_assoc] at read
    exact read.symm

theorem Bounds.link_inside (g : Bounds l code) (arch : l.isa = .x86_64) :
    Within ⟨top l-8#64,8⟩ (outer l) := by
  have size : (outer l).bytes = 80 := by unfold outer; rw [arch]
  have lim := g.child.outer_valid
  change (outer l).base.toNat + (outer l).bytes ≤ 2^64 at lim
  have short : top l - 8#64 = (outer l).base + BitVec.ofNat 64 72 := by
    rw [top,size,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [short]
  exact offset_within lim (by omega : 72+8 ≤ (outer l).bytes) (by decide)

end Discv5.LookupStart
