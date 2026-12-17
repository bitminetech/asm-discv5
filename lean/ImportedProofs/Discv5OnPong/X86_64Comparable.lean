import ImportedProofs.Discv5OnPong.X86_64Contract
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  capacity : d.capacity = d'.capacity
  used : d.used = d'.used
  now : d.now = d'.now
  offsets : ∀ r : Word, r = 1 ∨ r = 2 ∨ r = 3 → field l i.query r ≠ 0#64 →
    OnPong.start (byteView initial.mem) (field l i.query r) =
      OnPong.start (byteView other.mem) (field l i.query r)
  sequence : (byteView initial.mem).read64 (l.state+104) = (byteView other.mem).read64 (l.state+104)
  choice : Selected i → refresh i (sequenceOf i) (indexOf i) = some (peerOf i) →
    SendMessage.PublicChoice
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d) (byteView initial.mem))
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d') (byteView other.mem))
  bindings : ∀ u u' j, (c.request u j).bind = (c'.request u' j).bind

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]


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

end Discv5.OnPong.X86_64
