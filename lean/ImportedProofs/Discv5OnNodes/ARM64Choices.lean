import ImportedProofs.Discv5OnNodes.ARM64AnswerTrace
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}


open Discv5.Bucket.ARM64 (saveTrace)

variable {b : Input}

def Choices (c : Driver l i book d code initial)
    (c' : Driver l b book' d' code other) : Prop :=
  i.purpose = 1 → i.lookup.active ≠ 0 → ∀ k : Option Nat, candidate i = k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (nextLookup i k) →
    ∀ trial' prior', (.request pos trial' prior') ∈ LookupAdvance.route (nextLookup b k) →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (nextLookup i k) book initial.mem d prior).sequence =
        (LookupAdvance.feed l (nextLookup b k) book' other.mem d' prior').sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (nextLookup i k) book initial.mem d pos trial prior)
        (LookupAdvance.planned l (nextLookup b k) book' other.mem d' pos trial' prior') ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial' prior' u') j).bind

end Discv5.RequestEnd.ARM64
