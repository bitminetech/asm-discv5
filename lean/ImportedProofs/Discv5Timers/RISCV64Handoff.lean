import ImportedProofs.Discv5Timers.Loans
import ImportedProofs.Discv5Timers.RISCV64Start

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

structure PreservedRegs (s t : Machine) : Prop where
  ptr : t.regs.get? .x9 = s.regs.get? .x9
  slot : t.regs.get? .x18 = s.regs.get? .x18
  count : t.regs.get? .x19 = s.regs.get? .x19
  clock : t.regs.get? .x20 = s.regs.get? .x20
  winner : t.regs.get? .x21 = s.regs.get? .x21
  work : t.regs.get? .x26 = s.regs.get? .x26

structure AtChild (l : Layout) (u : Machine) : Prop where
  sp : u.regs.get? .x2 = some (top l)
  live : Known u

structure Handoff (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial s u : Machine)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.regs.get? .PC = some target
  back : link u = back
  setup : Setup l code (ramView p s) (ramView p u)
  saved : PreservedRegs s u
  fixed : fixedRegs u = fixedRegs initial

variable {target back : Word}

theorem Handoff.resume {next : Op} (_o : Start p base l i b allocated code initial) (h : Pinned p base l i code initial op s)
    (call : Handoff p base l code initial s u target (sitePC base (position next)))
    (ret : Returned u t)
    (save : Retained l code (ramView p u) (ramView p t)) :
    Pinned p base l i code initial next t ∧ PreservedRegs s t := by
  have frame : Retained l code (ramView p (pushState p initial base 13)) (ramView p t) :=
    fun q hit => (save q hit).trans ((call.setup q (.inl hit)).trans (h.frame q hit))
  have kept : PreservedRegs s t :=
    ⟨(ret.saved 2 (by decide)).trans call.saved.ptr,
     (ret.saved 3 (by decide)).trans call.saved.slot,
     (ret.saved 4 (by decide)).trans call.saved.count,
     (ret.saved 5 (by decide)).trans call.saved.clock,
     (ret.saved 6 (by decide)).trans call.saved.winner,
     (ret.saved 11 (by decide)).trans call.saved.work⟩
  refine ⟨⟨ret.pc.trans (congrArg some call.back),
    ret.sp.trans call.sp,kept.work.trans h.work,ret.fixed.trans call.fixed,?_,
    frame,kept.ptr.trans h.ptr,kept.clock.trans h.clock⟩,kept⟩
  intro k hk
  rw [ret.saved k hk]
  exact call.live k hk

end Discv5.Timers.RISCV64
