import Proofs.Discv5NodeAddRISCV64PublicReference
import Proofs.Discv5NodeAddRISCV64CountResult

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem count_public {p q : Placement} {a b u v : Machine} {base bucket kind : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right)
    (frameA : Frame p a u) (frameB : Frame q b v)
    (loanA : StackFrame p a u) (loanB : StackFrame q b v)
    (scratchA : u.regs.get? .x10 = some (scratchBase a))
    (scratchB : v.regs.get? .x10 = some (scratchBase b))
    (bucketA : u.regs.get? .x11 = some bucket) (bucketB : v.regs.get? .x11 = some bucket)
    (kindA : u.regs.get? .x12 = some kind) (kindB : v.regs.get? .x12 = some kind)
    (pcA : u.regs.get? .PC = some (childPC base .count)) (pcB : v.regs.get? .PC = some (childPC base .count))
    (link : u.regs.get? .x1 = v.regs.get? .x1)
    (childA : Discv5.Requirements.NodeCount.RISCV64.Entry (view p u) u)
    (childB : Discv5.Requirements.NodeCount.RISCV64.Entry (view q v) v)
    {ta tb : Machine} {ea eb : List Discv5.Model.NodeCount.RISCV64.Observation}
    (runA : Discv5.Requirements.NodeCount.RISCV64.Completed u ta ea)
    (runB : Discv5.Requirements.NodeCount.RISCV64.Completed v tb eb) : ea = eb := by
  have tableA := congrArg Region.base (count_child_table entryA frameA scratchA).2.1
  have tableB := congrArg Region.base (count_child_table entryB frameB scratchB).2.1
  have pub : Discv5.Requirements.NodeCount.RISCV64.PublicEq (view p u) (view q v) u v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Discv5.Model.NodeCount.RISCV64.pc,pcA,pcB]
    · simp only [Discv5.Model.NodeCount.RISCV64.scratch,scratchA,scratchB,same.scratch]
    · exact tableA.trans (same.tableAddress.trans tableB.symm)
    · simp only [Discv5.Model.NodeCount.RISCV64.bucket,bucketA,bucketB]
    · simp only [Discv5.Model.NodeCount.RISCV64.kind,kindA,kindB]
    · simp only [Discv5.Model.NodeCount.RISCV64.link,link]
    · intro i inside
      change Discv5.Model.NodeCount.RISCV64.tableBase (view p u) u = tableBase p a at tableA
      change Discv5.Model.NodeCount.RISCV64.tableBase (view q v) v = tableBase q b at tableB
      rw [tableA,tableB,count_slot_view entryA loanA inside,count_slot_view entryB loanB inside]
      have fields := same.slots i inside
      simp only [Slot.countView,fields.marker,fields.bucket,fields.added]
  exact RISCV64.discv5_node_count.equal.publicTrace _ _ u v ta tb ea eb childA childB pub runA runB

end Discv5.NodeAdd.RISCV64
