import ImportedProofs.Discv5OnPong.RISCV64Contract
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other) : Prop where
  stack : stackPointer initial = stackPointer other
  capacity : d.capacity = d'.capacity
  used : d.used = d'.used
  now : d.now = d'.now
  offsets : ∀ r : Word, r = 1 ∨ r = 2 ∨ r = 3 → field l i.query r ≠ 0#64 →
    OnPong.start (ramView p initial) (field l i.query r) =
      OnPong.start (ramView p other) (field l i.query r)
  sequence : (ramView p initial).read64 (l.state+104) = (ramView p other).read64 (l.state+104)
  choice : Selected i → refresh i (sequenceOf i) (indexOf i) = some (peerOf i) →
    SendMessage.PublicChoice
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d) (ramView p initial))
      (RequestStart.packet (sendLayout l) (ask l (peerOf i)) (after i d') (ramView p other))
  bindings : ∀ u u' j, (c.request u j).bind = (c'.request u' j).bind

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace base initial) = (startTrace base other) ∧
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
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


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

end Discv5.OnPong.RISCV64
