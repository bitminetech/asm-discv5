import ImportedProofs.Discv5RequestStart.ARM64Contract
namespace Discv5.RequestStart.ARM64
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i a code initial)
    (d : Driver l i' a code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  first : vacant l initial.mem = vacant l other.mem
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l initial.mem) →
    (message l a initial.mem).kind = (message l a other.mem).kind ∧
    (message l a initial.mem).sequence = (message l a other.mem).sequence ∧
    (message l a initial.mem).distances = (message l a other.mem).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l initial.mem) →
    SendMessage.PublicChoice (packet l a i initial.mem) (packet l a i' other.mem) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : State}
variable {d : Driver l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l initial.mem) = (script l other.mem) := by
  rw [script,script,same.first]

theorem local_trace (same : Comparable c d) :
    (startTrace initial l) = (startTrace other l) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]


end Discv5.RequestStart.ARM64
