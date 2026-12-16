import ImportedProofs.Discv5Reply.RISCV64First

noncomputable section

namespace Discv5.Reply.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

structure Back (base : Address) (l : Layout) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC base 16)
  sp : t.regs.get? .x2 = some l.sp
  work : t.regs.get? .x26 = some l.scratch.base
  saved : ∀ j < 13, ∃ w, savedGpr t j = some w

theorem protected_regs {xs} (entry : MsgFinish.RISCV64.Entry p s (childPC base .finishMessage))
    (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) s t xs) : fixedRegs t = fixedRegs s := by
  have kept := (links.finish.abi p s (childPC base .finishMessage) t xs entry run).2.2.2
  exact Prod.ext (kept.registers .x3 (by decide)) (kept.registers .x4 (by decide))

theorem first_fixed (p : Placement) (base : Address) (l : Layout) (initial : Machine) :
    fixedRegs (first p base initial l) = fixedRegs initial := by
  unfold fixedRegs
  apply Prod.ext
  all_goals
    dsimp only
    rw [first_reg _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact push_preserves p initial base _ (by decide) (by decide) (by decide) 13

theorem Start.after_finish {xs} (o : Start p base l i r code initial) (entry : MsgFinish.RISCV64.Entry p (first p base initial l) (childPC base .finishMessage))
    (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs) : Back base l t ∧ fixedRegs t = fixedRegs initial := by
  have abi := links.finish.abi p (first p base initial l) (childPC base .finishMessage) t xs entry run
  have regs := (protected_regs entry run).trans (first_fixed p base l initial)
  refine ⟨?_,regs⟩
  have ra : link (first p base initial l) = sitePC base 16 := by
    unfold link
    rw [first_link]; rfl
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans o.initial_regs.1,?_,?_⟩
  · exact (abi.2.2.1 11 (by decide)).trans (first_work p base initial l)
  intro j hj
  rw [abi.2.2.1 j hj]
  exact o.saved_present j hj

end Discv5.Reply.RISCV64
