import ImportedProofs.Discv5OnNodes.Parallel
import ImportedProofs.Discv5LookupAdvance.Choices
import ImportedProofs.Discv5LookupAdvance.RISCV64Permit
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

open Discv5.Bucket.RISCV64 (slotAddress)

variable {r : Input}

structure ScanPublic (c : Driver p base l i peers d code initial)
    (c' : Driver p base l r peers' d' code other) : Prop where
  stack : stackPointer initial = stackPointer other
  keys : ScanAgreement i r
  capacity : i.capacity = r.capacity
  used : i.used = r.used
  choices : ∀ pos trial prior, (.request pos trial prior) ∈ route i →
    ∀ trial' prior', (.request pos trial' prior') ∈ route r →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (feed l i peers (ramView p initial) d prior).sequence =
        (feed l r peers' (ramView p other) d' prior').sequence ∧
      SendMessage.PublicChoice (planned l i peers (ramView p initial) d pos trial prior)
        (planned l r peers' (ramView p other) d' pos trial' prior') ∧
      ∀ u u', ((c.request pos trial prior u) j).bind = ((c'.request pos trial' prior' u') j).bind

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l r peers' d' code other}

theorem scan_local (same : ScanPublic c c') :
    (startTrace base initial l i) = (startTrace base other l r) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved,same.keys.slot]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


end Discv5.LookupAdvance.RISCV64
