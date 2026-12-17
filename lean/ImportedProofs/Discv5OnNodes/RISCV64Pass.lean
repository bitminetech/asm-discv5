import ImportedProofs.Discv5OnPong.Loans
import ImportedProofs.Discv5OnNodes.RISCV64Recover
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

structure AtChild (l : Layout) (u : Machine) : Prop where
  sp : u.regs.get? .x2 = some (top l)
  live : Known u

structure Handoff (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial s u : Machine)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.regs.get? .PC = some target
  back : link u = back
  setup : Setup l code (ramView p s) (ramView p u)
  work : u.regs.get? .x26 = some l.scratch.base
  fixed : fixedRegs u = fixedRegs initial
  frame : Retained l code (ramView p (pushState p initial base 13)) (ramView p u)

variable {u : Machine} {target back prev : Address}

theorem Handoff.resume (h : Handoff p base l code initial s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → (ramView p t).read8 q = (ramView p u).read8 q) :
Pinned p base l code initial back t := by
  refine ⟨ret.pc.trans (congrArg some h.back),ret.sp.trans h.sp,
    (ret.saved 11 (by decide)).trans h.work,ret.fixed.trans h.fixed,?_,
    fun q hit => (save q hit).trans (h.frame q hit)⟩
  intro k hk
  rw [ret.saved k hk]
  exact h.live k hk

end Discv5.OnNodes.RISCV64
