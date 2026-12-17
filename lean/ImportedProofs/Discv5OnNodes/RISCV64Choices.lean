import ImportedProofs.Discv5OnNodes.RISCV64AnswerTrace
namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}


open Discv5.Bucket.RISCV64 (slotAddress)

variable {b : Input}

def Choices (c : Driver p base l i book d code initial)
    (c' : Driver p base l b book' d' code other) : Prop :=
  i.purpose = 1 → i.lookup.active ≠ 0 → ∀ k : Option Nat, candidate i = k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (nextLookup i k) →
    ∀ trial' prior', (.request pos trial' prior') ∈ LookupAdvance.route (nextLookup b k) →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (nextLookup i k) book (ramView p initial) d prior).sequence =
        (LookupAdvance.feed l (nextLookup b k) book' (ramView p other) d' prior').sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (nextLookup i k) book (ramView p initial) d pos trial prior)
        (LookupAdvance.planned l (nextLookup b k) book' (ramView p other) d' pos trial' prior') ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial' prior' u') j).bind

end Discv5.RequestEnd.RISCV64
