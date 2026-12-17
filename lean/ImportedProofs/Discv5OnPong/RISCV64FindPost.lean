import ImportedProofs.Discv5OnPong.RISCV64FindEntry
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

theorem find_return {u : Machine} {ys} (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_node_find.equal.abi p u t (childPC base .node_find) ys entry run
  obtain ⟨pc,sp,saved,keep⟩ := abi
  exact ⟨pc,sp,saved,Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)⟩

theorem find_frame {u : Machine} {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .node_find) (sitePC base 89))
    (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
    Setup l code (ramView p u) (ramView p t) := by
  have frame := (RISCV64.discv5_node_find.equal.memorySafety p u t (childPC base .node_find) ys entry run).2
  intro q hit
  have area : Reply.footprint l (reserve l code) q :=
    hit.elim (fun z => .inl (.inl (.inl z))) (fun z => (o.retire.data z).1)
  have outside : ¬ NodeFind.RISCV64.OwnedPhysical p u (p.physical q) := by
    rintro ⟨z,owned,same⟩
    have below := call.find_stack o owned
    have loc := o.linear.unique _ _ area (below.area o.envelope o.retire) same
    subst z
    exact below.separate o.envelope o.retire hit
  exact congrArg (fun v => Option.getD v 0) (frame _ outside)

theorem find_post {u : Machine} {ys} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .node_find) (sitePC base 89))
    (arg : FindArgs l j u)
    (data : Searchable l i j (ramView p u))
    (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
    Pinned p base l code initial (sitePC base 89) t ∧
      t.regs.get? .x10 = some (foundAddress l i j) ∧
      Unchanged l (ramView p s) (ramView p t) := by
  have value := RISCV64.discv5_node_find.equal.reference p u t (childPC base .node_find) ys entry run
  have frame := find_frame o call entry run
  have done := call.resume (find_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [NodeFind.RISCV64.resultAddress,arg.result d data,arg.table data] at value
  unfold foundAddress
  cases hit : found i j <;> rw [hit] at value
  case none => exact value
  case some k =>
    change t.regs.get? .x10 = some (NodeFind.RISCV64.slotAddress (l.state+2096) k) at value
    rw [NodeFind.RISCV64.slotAddress,Nat.mul_comm] at value
    exact value

end Discv5.OnPong.RISCV64
