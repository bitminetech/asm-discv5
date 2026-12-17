import ImportedProofs.Discv5OnPong.ARM64Contract
namespace Discv5.OnPong.ARM64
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

variable {c : Driver l i d code initial}

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  capacity : d.capacity = d'.capacity
  used : d.used = d'.used
  now : d.now = d'.now
  offsets : ∀ r : Word, r = 1 ∨ r = 2 ∨ r = 3 → field l i.query r ≠ 0#64 →
    OnPong.start initial.mem (field l i.query r) =
      OnPong.start other.mem (field l i.query r)
  sequence : initial.mem.read64 (l.state+104) = other.mem.read64 (l.state+104)
  choice : Selected i → refresh i (sequenceOf i) (indexOf i) = some (peerOf i) →
    SendMessage.PublicChoice
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d) initial.mem)
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d') other.mem)
  bindings : ∀ u u' j, (c.request u j).bind = (c'.request u' j).bind

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]


theorem Comparable.slot_eq (same : Comparable c c') : slot l d = slot l d' := by
  unfold slot SendMessage.queueRecord
  rw [same.used]

theorem Comparable.base_eq (same : Comparable c c') (off : Nat) :
    baseAt l d off = baseAt l d' off := by
  rw [baseAt,baseAt,same.slot_eq]

theorem Comparable.route_eq (same : Comparable c c') : route i d = route i d' := by
  have eq : ∀ a b : SendMessage.Input, a.capacity = b.capacity → a.used = b.used →
      route i a = route i b := by
    intro a b capacity used
    cases a
    cases b
    simp only at capacity used
    subst_vars
    rfl
  exact eq d d' same.capacity same.used

end Discv5.OnPong.ARM64
