import ImportedProofs.Discv5OnNodes.ARM64Contract

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  capacity : d.capacity = d'.capacity
  used : d.used = d'.used
  now : d.now = d'.now
  offsets : ∀ r : Word, r = 1 → field l i.query r ≠ 0#64 →
    OnPong.start initial.mem (field l i.query r) =
      OnPong.start other.mem (field l i.query r)

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

end Discv5.OnNodes.ARM64
