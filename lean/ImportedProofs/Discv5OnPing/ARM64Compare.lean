import ImportedProofs.Discv5OnPing.Visible
import ImportedProofs.Discv5OnPing.ARM64Outcome

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open Discv5.Bucket.ARM64 (saveTrace)
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))} {other v v' : State} {e f : Trace}

structure Comparable (table : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) (initial other : State) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  input : Table.Visible initial.mem other.mem l table

theorem local_trace (same : Comparable d c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

end Discv5.OnPing.ARM64
