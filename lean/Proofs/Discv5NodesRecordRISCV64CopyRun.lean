import Proofs.Discv5NodesRecordRISCV64CopyLoan

namespace Discv5.NodesRecord.RISCV64

open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState)
open Discv5.NodeAdd.RISCV64 (copyPlacement copy_child_kept)
open Discv5.Copy.RISCV64 (pointer sourcePointer count output outputBacking)

structure CopyResume {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s t : Machine) : Prop where
  domain : PreservesFixed s t
  pc : t.regs.get? .PC = some (sitePC base 49)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  work : t.regs.get? .x26 = some l.workspace.base
  record : t.regs.get? .x20 = some l.record.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  bytes : RecordAt (recordView l (view p t).byteAt) d.wire
  frame : ∀ physical : Address, (∀ a, l.record.Contains a → physical ≠ p.physical a) →
    t.mem[physical.toNat]? = (pushState p s base 13).mem[physical.toNat]?

set_option maxHeartbeats 1200000 in
theorem copy_run (proof : Equal Copy.RISCV64.requirements)
    {l : Layout} {d : Descriptor l} {s t : Machine} {p : Placement} {base : Address}
    (v : l.Valid) (h : HeaderEntry l p s base) (small : d.wire.size ≤ 300)
    (loan : CopyLoad l p s base) (site : CopySite d p base s t) :
    ∃ u trace, Copy.RISCV64.Call (childPC base .copy) t u trace ∧
      trace.length = Target.riscv64.copySteps d.wire.size ∧ CopyResume d p base s u := by
  have entry := site.entry v h small loan
  have size : (Copy.RISCV64.count t).toNat = d.wire.size := by
    rw [Copy.RISCV64.count,site.len]; exact d.source_count v
  have dst : pointer t = d.recordData.base := by rw [pointer,site.dst]; rfl
  have src : sourcePointer t = d.inputSpan.base := by rw [sourcePointer,site.src]; rfl
  have ret : Copy.RISCV64.link t = sitePC base 49 := by rw [Copy.RISCV64.link,site.ret]; rfl
  obtain ⟨u,trace,done,kept,steps,frame,raw⟩ :=
    copied (d := d) (p := copyPlacement p) (s := t) (base := childPC base .copy) proof v small site.header site.event dst src size entry (site.ram h loan)
  have safety := proof.memorySafety
  simp only [Copy.RISCV64.requirements] at safety
  have ram := (safety _ _ _ _ _ entry done).2.2.2.2
  have live : Live p s u := ⟨site.live.1.trans (copy_child_kept kept), site.live.2.trans ram⟩
  have domain : PreservesFixed s u := by
    intro r fixed found
    unfold OnAddNode.RISCV64.Present
    rw [kept.protectedRegisters r fixed]
    exact site.domain r fixed found
  refine ⟨u,trace,done,steps,domain,done.returns.trans (congrArg some ret),live,
    (kept.protectedRegisters _ rfl).trans site.sp,(kept.protectedRegisters _ rfl).trans site.work,
    (kept.protectedRegisters _ rfl).trans site.record,
    (kept.protectedRegisters _ rfl).trans site.request,(kept.protectedRegisters _ rfl).trans site.lookup,raw,?_⟩
  intro physical away
  have out : ¬outputBacking (copyPlacement p) t physical.toNat := by
    rintro ⟨i,bound,eq⟩
    have hit : (output t).Contains (pointer t + BitVec.ofNat 64 i) :=
      offset_in_region entry.outputFit bound
    rw [dst] at eq
    have shape : output t = d.recordData := by rw [output,dst,size]; rfl
    rw [shape,dst] at hit
    exact away _ ((d.record_payload v small).2 _ hit) (BitVec.eq_of_toNat_eq eq)
  exact (frame _ out).trans (site.frame physical away)

end Discv5.NodesRecord.RISCV64
