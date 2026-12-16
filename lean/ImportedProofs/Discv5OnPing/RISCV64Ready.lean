import ImportedProofs.Discv5OnPing.RISCV64Identifier

noncomputable section

namespace Discv5.OnPing.RISCV64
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

theorem protected_regs {xs} (entry : ReqidOut.RISCV64.Entry p s (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) s t xs) : fixedRegs t = fixedRegs s := by
  have kept := (links.finish.abi p s (childPC base .identifier) t xs entry run).2.2.2
  exact Prod.ext (kept.registers .x3 (by decide)) (kept.registers .x4 (by decide))

theorem Start.id_done {xs} (o : Start p base l i r code initial)
    (back : Back base l initial 21 s) (args : Args p l r (identifierCall s base l.scratch.base))
    (entry : ReqidOut.RISCV64.Entry p (identifierCall s base l.scratch.base) (childPC base .identifier))
    (frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (identifierCall s base l.scratch.base)))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) (identifierCall s base l.scratch.base) t xs) :
    Writing p base l r code initial 24 r.idBytes t := by
  have abi := links.finish.abi p (identifierCall s base l.scratch.base) (childPC base .identifier) t xs entry run
  have out := finish_bytes args entry run
  have same := frame.partial.trans (finish_effect args o.space o.distinct entry run)
  have regs : fixedRegs (identifierCall s base l.scratch.base) = fixedRegs initial := by
    unfold fixedRegs
    refine Eq.trans ?_ back.fixed
    exact Prod.ext (id_other _ _ _ .x3 (by decide) (by decide) (by decide) (by decide) (by decide))
      (id_other _ _ _ .x4 (by decide) (by decide) (by decide) (by decide) (by decide))
  have kept := (protected_regs entry run).trans regs
  have ra : link (identifierCall s base l.scratch.base) = sitePC base 24 := by
    unfold link
    rw [id_link]; rfl
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans ?_,?_,?_,kept,out.1,same,out.2,?_⟩
  · exact (id_other _ _ _ .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans back.sp
  · exact (abi.2.2.1 11 (by decide)).trans
      ((id_other _ _ _ .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans back.work)
  · exact (abi.2.2.1 3 (by decide)).trans (id_endpoint _ _ _)
  · intro j hj _
    rw [abi.2.2.1 j hj]
    exact id_saved back j hj

end Discv5.OnPing.RISCV64
