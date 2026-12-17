import ImportedProofs.Discv5LookupStart.Child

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
open NodesSend (level nested)

def Below (l : Layout) (q : Address) :=
  l.sp.toNat ≤ q.toNat ∧ q.toNat < (top l).toNat

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
  {k : Fin 4} {n : Nat} {q : Address} {r : Region}

theorem Below.frame (hit : Below l q) (e : Bounds l code) (g : Space l d (reserve l code)) :
    (outer l).Contains q ∨ nested l q := by
  have hi := e.child.top
  have pos := LookupAdvance.outer_pos l
  have base : (outer l).base.toNat = l.sp.toNat + (upper l).bytes + l.linkBytes := by
    change (level l + BitVec.ofNat 64 l.linkBytes).toNat = _
    rw [BitVec.toNat_add,e.child.level_nat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  obtain ⟨low,high⟩ := hit
  rw [e.top_nat] at high
  by_cases le : (outer l).base.toNat ≤ q.toNat
  · exact .inl ⟨le,by omega⟩
  right
  by_cases up : (upper l).base.toNat ≤ q.toNat
  · exact .inl ⟨up,by have := g.upper_base; omega⟩
  right
  have b : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have size : l.stack.bytes = l.depth + l.linkBytes := rfl
  have room := g.valid.stackRoom
  have := g.upper_base
  unfold Region.Contains
  omega

theorem Below.separate (hit : Below l q) (e : Bounds l code) (g : Space l d (reserve l code)) :
    ¬ (borrow l code q ∨ Reply.Data l q) := by
  rintro (b|data)
  · exact (hit.frame e g).elim (e.child.separate q b) (LookupAdvance.loan_region g (.inl b)).2
  · exact (hit.frame e g).elim (LookupAdvance.data_region g data).2.1
      (LookupAdvance.data_region g data).2.2

theorem Below.area (hit : Below l q) (e : Bounds l code) (g : Space l d (reserve l code)) :
    Reply.footprint l (reserve l code) q := by
  rcases hit.frame e g with a | b | c
  · exact .inl (.inr a)
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))

theorem updates_inside (v : l.Valid d) (k : Fin 4) : Within (updates l k) (lookupArea l k) :=
  offset_within (lookup_inside v k).1 (Nat.le_refl 1848) (by decide)

theorem node_inside (v : l.Valid d) (bound : n < NodeFind.slotCount) :
    Within ⟨(memberArea l n).base,104⟩ l.stateArea := by
  change n < 442 at bound
  exact offset_within (off := 2096+448*n) (n := 104) v.state.1
    (by change 2096+448*n+104 ≤ 245392; omega) (by decide)

theorem member_apart (v : l.Valid d) (bound : n < NodeFind.slotCount) (k : Fin 4) :
    (⟨(memberArea l n).base,104⟩ : Region).Disjoint (lookupArea l k) := by
  change n < 442 at bound
  have len : l.stateArea.bytes = 245392 := rfl
  exact SendMessage.offsets_apart (off := 2096+448*n) (n := 104)
    (other := 238000+1848*k.val) (size := 1848) v.state.1 (by omega) (by omega) (by decide) (by decide)

theorem local_apart (v : l.Valid d) (k : Fin 4) :
    (⟨l.state+72,32⟩ : Region).Disjoint (lookupArea l k) := by
  have len : l.stateArea.bytes = 245392 := rfl
  exact SendMessage.offsets_apart (off := 72) (n := 32) (other := 238000+1848*k.val)
    (size := 1848) v.state.1 (by omega) (by omega) (by decide) (by decide)

theorem local_inside (v : l.Valid d) : Within ⟨l.state+72,32⟩ l.stateArea :=
  offset_within (off := 72) (n := 32) v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)

theorem work_inside (g : Space l d code) : Within ⟨l.scratch.base+8,8⟩ l.scratch :=
  g.scratch_inside (off := 8) (by decide) (by decide)

end Discv5.LookupStart
