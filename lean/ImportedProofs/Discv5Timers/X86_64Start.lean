import ImportedProofs.Discv5Timers.Spill
import ImportedProofs.Discv5Timers.X86_64Audit

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



structure Start (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base = top l
  work : initial.regs.rdi = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : Canonical initial
  back : canonical (continuation initial) = true
  context : ∃ d, Transport l (reserve l code) (byteView initial.mem) i.now d
  schedule : Describes l code b i allocated (byteView initial.mem)

namespace Start
variable (o : Start l i b allocated code initial)
include o

theorem parent : own l = ⟨(stack initial).base,64⟩ := by
  unfold own LookupStart.own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 56 ≤ 64) _)⟩

theorem save : SaveFrame l code (byteView initial.mem) (byteView (frameState initial).mem) := by
  intro q _ free
  exact spills_outside o.entry 6 (by decide) (fun h => free (o.covers h))

theorem text : ∀ q, code q → (byteView (frameState initial).mem).read8 q = (byteView initial.mem).read8 q :=
  o.save.text o.envelope

theorem data : ∃ d, Transport l (reserve l code) (byteView (frameState initial).mem) i.now d := by
  obtain ⟨d,t⟩ := o.context
  exact ⟨d,t.same (o.save.same o.envelope)⟩

omit o in
theorem spill_safe : Stable initial (frameState initial) := by
  exact ⟨rfl⟩

end Start

theorem Pinned.text (h : Pinned l i code initial op s) (o : Start l i b allocated code initial) :
    ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q :=
  fun q hit => (h.frame q (.inl hit)).trans (o.text q hit)

end Discv5.Timers.X86_64
