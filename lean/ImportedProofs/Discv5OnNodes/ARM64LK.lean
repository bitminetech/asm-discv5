import ImportedProofs.Discv5OnNodes.Parallel
import ImportedProofs.Discv5LookupAdvance.Choices
import ImportedProofs.Discv5LookupAdvance.ARM64Permit
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

open Discv5.Bucket.ARM64 (saveTrace)

variable {r : Input}

structure ScanPublic (c : Driver l i peers d code initial)
    (c' : Driver l r peers' d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  keys : ScanAgreement i r
  capacity : i.capacity = r.capacity
  used : i.used = r.used
  choices : ∀ pos trial prior, (.request pos trial prior) ∈ route i →
    ∀ trial' prior', (.request pos trial' prior') ∈ route r →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (feed l i peers initial.mem d prior).sequence =
        (feed l r peers' other.mem d' prior').sequence ∧
      SendMessage.PublicChoice (planned l i peers initial.mem d pos trial prior)
        (planned l r peers' other.mem d' pos trial' prior') ∧
      ∀ u u', ((c.request pos trial prior u) j).bind = ((c'.request pos trial' prior' u') j).bind

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l r peers' d' code other}

theorem scan_local (same : ScanPublic c c') :
    (startTrace initial l i) = (startTrace other l r) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,same.keys.slot,and_self]


end Discv5.LookupAdvance.ARM64
