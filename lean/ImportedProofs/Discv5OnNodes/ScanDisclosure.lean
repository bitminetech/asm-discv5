import ImportedProofs.Discv5LookupAdvance.Releases

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

/-- A lookup can follow a different private candidate representation
    while making the same public choices. Pair requests by position,
    preserving the two actual delivery lists and the two queue frames. -/
inductive ScanReleases (l : Layout) (i r : Input) (code : Word → Prop)
    (peers peers' : Peers) (initial other : Memory) (d d' : SendMessage.Input) :
    List Op → List Op → Memory → Memory → Memory → Memory → Prop where
  | nil {s s'} : ScanReleases l i r code peers peers' initial other d d' [] [] s s' s s'
  | keep {xs ys s s' u u' t t' op}
      (localOp : (∃ part, op = .body part) ∨ (∃ pos, op = .distances pos))
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (tail : ScanReleases l i r code peers peers' initial other d d' xs ys u u' t t') :
      ScanReleases l i r code peers peers' initial other d d' (op::xs) (op::ys) s s' t t'
  | request {xs ys s s' u u' v v' t t' pos trial prior trial' prior'}
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (out : RequestStart.Releases l (loan l code)
        (deliveries l i peers initial d pos trial prior)
        (deliveries l r peers' other d' pos trial' prior') u u' v v')
      (tail : ScanReleases l i r code peers peers' initial other d d' xs ys v v' t t') :
      ScanReleases l i r code peers peers' initial other d d' (.request pos trial prior::xs) (.request pos trial' prior'::ys) s s' t t'
  | done {xs ys s s' u u' v v' t t'}
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (out : Publication l i code u v) (out' : Publication l r code u' v')
      (tail : ScanReleases l i r code peers peers' initial other d d' xs ys v v' t t') :
      ScanReleases l i r code peers peers' initial other d d' (.done::xs) (.done::ys) s s' t t'

end Discv5.LookupAdvance
