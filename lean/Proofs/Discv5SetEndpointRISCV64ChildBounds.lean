import Proofs.Discv5SetEndpointRISCV64NativeResult
import Equal.Discv5StoreBERISCV64

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem entry_child_bounded {p : Placement} {s t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (entry : Discv5.EntrySet.RISCV64.Entry p s base)
    (done : Discv5.EntrySet.RISCV64.Completed base s t trace) : trace.length ≤ 14504 := by
  obtain ⟨u,other,otherDone,bound,native,extension,progress,unique⟩ :=
    _root_.RISCV64.discv5_entry_set.equal.termination p s base entry
  have same := unique t trace done
  rw [same.2]
  exact bound

theorem store_child_bounded {p : Placement} {s t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (entry : Discv5.StoreBE.RISCV64.Entry (storePlacement p) base s)
    (done : Discv5.StoreBE.RISCV64.Call base s t trace) : trace.length ≤ 51 :=
  ((_root_.RISCV64.discv5_store_be.equal.termination (storePlacement p) base s entry).2 t trace done).2

theorem endpoint_store_child_bounded {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (entry : Discv5.StoreBE.RISCV64.Entry (storePlacement p) base s)
    (done : Discv5.StoreBE.RISCV64.Call base s t trace)
    (length : s.regs.get? .x12 = some (portWidth p initial)) : trace.length ≤ 15 := by
  have exactCount := ((_root_.RISCV64.discv5_store_be.equal.termination (storePlacement p) base s entry).2 t trace done).1
  have size : (Discv5.StoreBE.RISCV64.output s).size ≤ 2 := by
    simp only [Discv5.StoreBE.RISCV64.output,Discv5.StoreBE.RISCV64.count,length,Option.getD_some]
    rw [port_width_nat]
    split <;> omega
  omega

end Discv5.SetEndpoint.RISCV64
