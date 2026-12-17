import ImportedProofs.Discv5RequestsResend.ARM64Contract
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i a code initial)
    (d : Driver l i' a code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  flags : ∀ j : Fin 32, marker initial.mem l j.val = marker other.mem l j.val
  nodes : ∀ j, pair initial.mem l j a 0 = pair other.mem l j a 0
  endpoints : ∀ j, pair initial.mem l j a 72 = pair other.mem l j a 72
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l initial.mem a) →
    (wireAt initial.mem l j.val).kind = (wireAt other.mem l j.val).kind ∧
    (wireAt initial.mem l j.val).sequence = (wireAt other.mem l j.val).sequence ∧
    (wireAt initial.mem l j.val).distances = (wireAt other.mem l j.val).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l initial.mem a) →
    SendMessage.PublicChoice ((issue l initial.mem a i j).input) ((issue l other.mem a i' j).input) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : State}
variable {d : Driver l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l initial.mem a) = (script l other.mem a) := by
  have one (j : Fin 32) : visit l initial.mem a j = visit l other.mem a j := by
    rw [visit,visit,same.flags j,same.nodes j,same.endpoints j]
  have go (n : Nat) : visits l initial.mem a n = visits l other.mem a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,ih]
      split
      · rw [one]
      · rfl
  rw [script,script,go]

theorem local_trace (same : Comparable c d) :
    (startTrace initial l) = (startTrace other l) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]


end Discv5.RequestsResend.ARM64
