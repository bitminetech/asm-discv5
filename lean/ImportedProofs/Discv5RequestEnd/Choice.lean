import ImportedProofs.Discv5RequestEnd.Permissions
import ImportedProofs.Discv5LookupAdvance.Choices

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

open LookupAdvance (initialFeed)
variable {r : Fin 32} {a : Option Nat}

theorem Writes.early (change : Writes l m n (cleared i :: replies i a))
    (v : l.Valid d) (layout : LayoutAt l i d r) (hit : candidate i = a)
    (valid : (nextLookup i a).Valid) (off : Nat) (small : off+8 ≤ 184) :
    SameBytes m n (atOffset l.stateArea off 8) := by
  have len : l.stateArea.bytes = 245392 := rfl
  have early := offset_within (off := off) (n := 8) v.state.1 (by omega) (by decide)
  refine ⟨early.1,?_⟩
  intro q inside
  have miss : q ≠ i.request+124 := by
    intro eq
    have sep : (atOffset l.stateArea off 8).Disjoint (record l r.val) :=
      offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
    apply sep q
    refine ⟨inside,?_⟩
    rw [eq,layout.req]
    exact mem_byte (record_inside v r.isLt).1 (j := 124) (by change 124 < 152; decide)
  rw [change q (.inl (early.2 _ inside))]
  simp only [cleared,List.foldl_cons,effect,if_neg miss]
  cases a with
  | none => rfl
  | some b =>
    have bound : b < 16 := by
      have size := congrArg List.length (preserves_candidates (answer i) b i.lookup.candidates)
      simp only [List.length_map] at size
      exact Nat.lt_of_lt_of_le (match_bound hit) (size ▸ valid.1)
    let slot : Fin 16 := ⟨b,bound⟩
    let addr := Reference.CandidateFind.slotAddress i.lookupBase b + 104
    have cell : Within (⟨addr,8⟩ : Region) (lookupArea l i.lookup.lookup) := by
      have sub := flag_in slot (lookup_inside v i.lookup.lookup).1
      rw [show flagArea l i.lookup.lookup slot =
          (⟨(candidateArea l i.lookup.lookup slot).base+104,8⟩ : Region) from
        congrArg (fun q => Region.mk q 8) (flag_base ..),LookupAdvance.candidate_address,← layout.lookup] at sub
      exact sub
    have avoid : ¬(q-addr).toNat < 8 := by
      intro short
      have present := mem_byte cell.1 (j := (q-addr).toNat) short
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm addr,BitVec.sub_add_cancel] at present
      have sep : (atOffset l.stateArea off 8).Disjoint (lookupArea l i.lookup.lookup) :=
        offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
      exact sep q ⟨inside,cell.2 _ present⟩
    change (if (q-addr).toNat < 8 then (answer i).extractLsb' (8*(q-addr).toNat) 8 else _) = _
    rw [if_neg avoid]

theorem Writes.counters (change : Writes l m n (cleared i :: replies i a))
    (v : l.Valid d) (layout : LayoutAt l i d r) (hit : candidate i = a)
    (valid : (nextLookup i a).Valid) :
    initialFeed l n d = initialFeed l m d := by
  unfold initialFeed
  exact congrArg₂ (LookupAdvance.Feed.mk d)
    ((change.early v layout hit valid 176 (by decide)).first (Nat.le_refl 8))
    ((change.early v layout hit valid 104 (by decide)).first (Nat.le_refl 8))

end Discv5.RequestEnd
