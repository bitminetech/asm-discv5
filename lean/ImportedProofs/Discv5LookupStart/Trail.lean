import ImportedProofs.Discv5LookupStart.Result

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

open LookupAdvance (Unchanged)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop}
  {m u t : Memory} {src : Address} {k : Fin 4} {r : Region}

theorem Mutation.slide (a : Mutation l (lookupArea l k) m u) (b : Mutation l r u t)
    (sub : Within r (lookupArea l k)) : Mutation l (lookupArea l k) m t :=
  fun q data miss => (b q data (fun h => miss (sub.2 q h))).trans (a q data miss)

theorem Setup.trail (g : Space l d (reserve l code)) (sub : Within r l.stateArea)
    (push : Setup l code m u) (stable : ∀ q, footprint l code q → ¬ r.Contains q → t.read8 q = u.read8 q) :
    Mutation l r m t ∧ ∀ q, borrow l code q → t.read8 q = u.read8 q := by
  refine ⟨fun q data miss => (stable q (g.data data).1 miss).trans (push.same q data),?_⟩
  intro q text
  exact stable q (.inl (.inl text)) fun b => (g.text q (.inl text)).2 (.inr (.inl (sub.2 q b)))

theorem Setup.read (h : Setup l code m u) (source : Source l src code) :
    ∀ j < 32, u.read8 (src+BitVec.ofNat 64 j) = m.read8 (src+BitVec.ofNat 64 j) := by
  intro j hj
  rcases source.input _ (mem_byte source.valid hj) with b | b
  · exact h _ (.inr (.inl b))
  · exact h _ (.inl (.inl b))

theorem prefix_inside (v : l.Valid d) (k : Fin 4) :
    Within ⟨(lookupArea l k).base,32⟩ (lookupArea l k) := by
  have h := offset_within (off := 0) (n := 32) (lookup_inside v k).1
    (by change 0+32 ≤ 1848; decide) (by decide)
  simpa only [atOffset,BitVec.add_zero] using h

theorem activation_edit (g : Space l d code) (write : Store l code m t ((lookupArea l k).base+32) 8 1) :
    Mutation l (lookupArea l k) m t := by
  have part : Within ⟨(lookupArea l k).base+32,8⟩ (lookupArea l k) :=
    offset_within (off := 32) (n := 8) (lookup_inside g.valid k).1
      (by change 32+8 ≤ 1848; decide) (by decide)
  have e := (write.edit part.1).enlarge part
  exact fun q b => e q (g.data b).1 (g.data b).2.2

end Discv5.LookupStart
