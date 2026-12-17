import ImportedProofs.Discv5Timers.Spill
import ImportedProofs.Discv5Timers.ARM64Audit

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

structure Start (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  context : ∃ d, Transport l (reserve l code) initial.mem i.now d
  schedule : Describes l code b i allocated initial.mem

namespace Start
variable (o : Start l i b allocated code initial)
include o

theorem parent : own l = ⟨(stack initial).base,96⟩ := by
  unfold own LookupStart.own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code initial.mem (pushed initial 6).mem := by
  intro q _ free
  apply Crypto.ARM64.Imported.read8_of_cell
  exact stack_prefix_outside (bytes := savedBytes initial 6) o.entry (by rw [saved_length])
    (fun h => free (o.covers h))

theorem text : ∀ q, code q → (pushed initial 6).mem.read8 q = initial.mem.read8 q :=
  o.save.text o.envelope

theorem data : ∃ d, Transport l (reserve l code) (pushed initial 6).mem i.now d := by
  obtain ⟨d,t⟩ := o.context
  exact ⟨d,t.same (o.save.same o.envelope)⟩

omit o in
theorem spill_safe : Stable initial (pushed initial 6) := by
  exact ⟨rfl⟩

end Start

theorem Pinned.text (h : Pinned l i code initial op s) (o : Start l i b allocated code initial) :
    ∀ q, code q → s.mem.read8 q = initial.mem.read8 q :=
  fun q hit => (h.frame q (.inl hit)).trans (o.text q hit)

end Discv5.Timers.ARM64
