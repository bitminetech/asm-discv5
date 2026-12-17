import ImportedProofs.Discv5Timers.Spill
import ImportedProofs.Discv5Timers.RISCV64Audit

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

structure Start (p : Placement) (base : Word) (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = top l
  work : initial.regs.get? .x10 = some l.scratch.base
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  linear : Linear p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  context : ∃ d, Transport l (reserve l code) (ramView p initial) i.now d
  schedule : Describes l code b i allocated (ramView p initial)

namespace Start
variable (o : Start p base l i b allocated code initial)
include o

theorem parent : own l = ⟨(stack initial).base,112⟩ := by
  unfold own LookupStart.own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.linear.unique q b area (.inl (.inl (.inl (.inr loc)))) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem text : ∀ q, code q → (ramView p (pushState p initial base 13)).read8 q = (ramView p initial).read8 q :=
  o.save.text o.envelope

theorem data : ∃ d, Transport l (reserve l code) (ramView p (pushState p initial base 13)) i.now d := by
  obtain ⟨d,t⟩ := o.context
  exact ⟨d,t.same (o.save.same o.envelope)⟩

theorem spill_safe : Stable initial (pushState p initial base 13) := by
  refine ⟨Prod.ext (push_preserves p initial base .x3 (by decide) (by decide) (by decide) 13)
    (push_preserves p initial base .x4 (by decide) (by decide) (by decide) 13),?_⟩
  intro _ k hk
  have cases' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨w,reg⟩ := o.entry.saved 0 (by decide)
    exact ⟨w,(push_preserves p initial base .x1 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 2 (by decide)
    exact ⟨w,(push_preserves p initial base .x9 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 3 (by decide)
    exact ⟨w,(push_preserves p initial base .x18 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 4 (by decide)
    exact ⟨w,(push_preserves p initial base .x19 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 5 (by decide)
    exact ⟨w,(push_preserves p initial base .x20 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 11 (by decide)
    exact ⟨w,(push_preserves p initial base .x26 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans reg⟩

end Start

theorem Pinned.text (h : Pinned p base l i code initial op s) (o : Start p base l i b allocated code initial) :
    ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q :=
  fun q hit => (h.frame q (.inl hit)).trans (o.text q hit)

end Discv5.Timers.RISCV64
