import ImportedProofs.Discv5SendMessage.RISCV64Whole
import ImportedProofs.Discv5RequestDispatch.RISCV64Known
import ImportedProofs.Discv5RequestsResend.RISCV64Boot
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

def remaining (idx : Nat) := BitVec.ofNat 64 (32 - idx)

open SendMessage.RISCV64 (OrdinarySlot OrdinaryStores)
open PacketEncode.RISCV64 (Ambient)

/-- Physical RAM used by the spill area, the deadline stores, and nested sends. -/
structure ResendStores (p : Placement) (l : Layout) (initial : Machine) : Prop where
  spill : ∀ j < 13, OrdinarySlot p (Bucket.RISCV64.slotAddress initial j)
  deadline : ∀ j : Fin 32, OrdinarySlot p ((record l j.val).base+128#64)
  child : ∀ (j : Fin 32) (m : Machine), m.regs.get? .x2 = some l.sp →
    OrdinaryStores p (selectSlot l j) m

structure Pinned (p : Placement) (base : Address) (l : Layout) (a : Fin 32) (code : Address → Prop) (initial : Machine) (idx : Nat) (next : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some next
  sp : s.regs.get? .x2 = some l.sp
  work : s.regs.get? .x26 = some l.scratch.base
  slot : s.regs.get? .x18 = some (record l idx).base
  fixed : fixedRegs s = fixedRegs initial
  live : Known s
  frame : Preserved l code (ramView p (pushState p initial base 13)) (ramView p s)
  peer : s.regs.get? .x9 = some (record l a.val).base
  left : s.regs.get? .x19 = some (remaining idx)
  ambient : ResendStores p l initial → Ambient p initial s

variable {idx : Nat} {q u : Address}

theorem Pinned.holds (h : Pinned p base l a code initial j.val q s) (o : Start p base l i a code initial) : Holding l j s :=
  ⟨o.arch,h.sp,h.work,h.slot,o.scratchAligned,o.linear.aligned,h.live⟩

theorem Pinned.resume (h : Pinned p base l a code initial j.val q s)
    (back : Resumed s t u) (hold : Holding l j t)
    (preserved : Preserved l code (ramView p s) (ramView p t))
    (native : ResendStores p l initial → Ambient p s t) : Pinned p base l a code initial j.val u t := by
  refine ⟨back.pc,hold.sp,hold.work,hold.slot,back.fixed.trans h.fixed,hold.saved,
    h.frame.trans preserved,?_,?_,fun ram => (h.ambient ram).trans (native ram)⟩
  · exact (back.saved 2 (by decide) (by decide)).trans h.peer
  · exact (back.saved 4 (by decide) (by decide)).trans h.left

abbrev Searching := @Pinned

end Discv5.RequestsResend.RISCV64
