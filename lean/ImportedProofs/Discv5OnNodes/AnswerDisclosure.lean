import ImportedProofs.Discv5OnNodes.AnswerKeys
import ImportedProofs.Discv5OnNodes.ScanDisclosure
import ImportedProofs.Discv5RequestEnd.Releases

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

theorem AnswerKeys.direct {i b : Input} (same : AnswerKeys i b) {xs}
    (result : reference i = ⟨xs,none⟩) : reference b = ⟨xs,none⟩ := by
  refine Eq.trans ?_ result
  by_cases purpose : i.purpose = 2
  · have eq := same.matchPeer purpose
    unfold peer at eq
    have identical : checked b = checked i := by
      funext j
      simp [checked,same.nodes,same.left,same.right]
    simp only [reference,follow,← same.purpose,if_pos purpose,eq,identical,same.request]
  have no : ¬(i.purpose = 1 ∧ i.lookup.active ≠ 0) := by
    intro h
    have bad := (advances i).mpr h
    rw [result] at bad
    contradiction
  have no' : ¬(b.purpose = 1 ∧ b.lookup.active ≠ 0) := by
    rintro ⟨purpose',live⟩
    have one := same.purpose.trans purpose'
    exact no ⟨one,by rw [same.active one]; exact live⟩
  have other : b.purpose ≠ 2 := by rw [← same.purpose]; exact purpose
  simp only [reference,follow,if_neg purpose,if_neg other,if_neg no,if_neg no',same.request]

inductive AnswerReleases (l : Layout) (i b : Input) (code : Address → Prop)
    (book book' : Peers) (initial other : Memory) (d d' : SendMessage.Input)
    (t t' : Memory) : Prop where
  | direct {xs} (status : reference i = ⟨xs,none⟩)
      (status' : reference b = ⟨xs,none⟩)
      (left : Writes l initial t xs) (right : Writes l other t' xs) :
      AnswerReleases l i b code book book' initial other d d' t t'
  | lookup {a u u'} (status : reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩)
      (status' : reference b = ⟨cleared b :: replies b a,some (nextLookup b a)⟩)
      (frame : Writes l initial u (cleared i :: replies i a))
      (frame' : Writes l other u' (cleared b :: replies b a))
      (data : Launch l (nextLookup i a) book d code u)
      (data' : Launch l (nextLookup b a) book' d' code u')
      (out : LookupAdvance.ScanReleases l (nextLookup i a) (nextLookup b a) (LookupStart.borrow l code) book book' u u' d d'
        (LookupAdvance.route (nextLookup i a)) (LookupAdvance.route (nextLookup b a)) u u' t t') :
      AnswerReleases l i b code book book' initial other d d' t t'

end Discv5.RequestEnd
