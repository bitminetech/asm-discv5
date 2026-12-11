import Proofs.Discv5NodeAddRISCV64CountEntry
import Proofs.Discv5NodeAddRISCV64FitsResult
import Proofs.Discv5NodeCountRISCV64Trace

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def countValue (p : Placement) (s : Machine) (bucket kind : Address) : Discv5.Reference.NodeCount.Result :=
  Discv5.Reference.NodeCount.count (fun i => ((tableView p s).slots i).countView) bucket kind

theorem count_slot_view {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : StackFrame p s t) {i : Nat} (inside : i < 442) :
    Discv5.Model.NodeCount.RISCV64.slotAt (view p t) (tableBase p s) i = ((tableView p s).slots i).countView := by
  let a := slotAddress (tableView p s) i
  change (⟨(view p t).byteAt (a + 104#64),(view p t).byteAt (a + 105#64),
    mappedBytes (view p t) (a + 120#64) 8⟩ : Discv5.Reference.NodeCount.Slot) =
    ⟨(view p s).byteAt (a + 104#64),(view p s).byteAt (a + 105#64),mappedBytes (view p s) (a + 120#64) 8⟩
  rw [frame.slotByte entry inside (j := 104) (by decide),frame.slotByte entry inside (j := 105) (by decide),
    frame.slotWord entry inside (off := 120) (by decide)]

theorem count_result {p : Placement} {s t : Machine} {base bucket kind : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (stackOnly : StackFrame p s t) (context : t.regs.get? .x10 = some (scratchBase s))
    (label : t.regs.get? .x11 = some bucket) (marker : t.regs.get? .x12 = some kind) :
    let result := countValue p s bucket kind
    Discv5.Requirements.NodeCount.RISCV64.referenceResult (view p t) t =
      (some (BitVec.ofNat 64 result.count),
        some (Discv5.Reference.NodeCount.resultAddress (tableBase p s) result.free),
        some (Discv5.Reference.NodeCount.resultAddress (tableBase p s) result.oldest)) := by
  obtain ⟨_,tableLoanEq,_⟩ := count_child_table entry frame context
  have table : Discv5.Model.NodeCount.RISCV64.tableBase (view p t) t = tableBase p s :=
    congrArg Region.base tableLoanEq
  have bucketEq : Discv5.Model.NodeCount.RISCV64.bucket t = bucket := by
    simp [Discv5.Model.NodeCount.RISCV64.bucket,label]
  have markerEq : Discv5.Model.NodeCount.RISCV64.kind t = kind := by
    simp [Discv5.Model.NodeCount.RISCV64.kind,marker]
  have slots :
      Discv5.Reference.NodeCount.count (Discv5.Model.NodeCount.RISCV64.slotAt (view p t) (tableBase p s)) bucket kind =
        countValue p s bucket kind := by
    unfold countValue Discv5.Reference.NodeCount.count
    apply Discv5.Model.NodeCount.RISCV64.scanSlots_congr
    exact fun i fit => count_slot_view entry stackOnly fit
  unfold Discv5.Requirements.NodeCount.RISCV64.referenceResult
  simp only [table,bucketEq,markerEq,slots]

theorem countValue_bound (p : Placement) (s : Machine) (bucket kind : Address) :
    (countValue p s bucket kind).count ≤ 442 := by
  have h := Discv5.Reference.NodeCount.prefix_count
    (fun i => ((tableView p s).slots i).countView) bucket kind 442
  change (countValue p s bucket kind).count = _ at h
  rw [h]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

end Discv5.NodeAdd.RISCV64
