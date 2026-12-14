import Requirements.Discv5IDVerifyRISCV64

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

private theorem scheduled_from_report {linked : LinkLayout} (c : Invocation linked)
    {env : c.Environment} {tick : Nat} {out : RegisterMachine} {logical : CPU}
    {run : ObservedInvocation c.layout c.ordinary linked env tick c.entered out c.cpu logical}
    {trace : List Access} {steps : Nat} (report : ReportedInvocation run trace steps) :
    c.Scheduled env tick trace steps out logical := by
  refine ⟨⟨run, report⟩, run.view.regs.pc.trans (congrArg some run.result.abi.continuation), ?_⟩
  intro width nonempty fetched
  have seen := report.within (.fetch (c.cpu.reg 1) width) fetched 0 nonempty
  exact c.continuationApart (by simpa using seen)

private theorem run_scheduled {linked : LinkLayout} (c : Invocation linked)
    (env : c.Environment) (tick : Nat) :
    ∃ out logical trace steps,
      ∃ run : ObservedInvocation c.layout c.ordinary linked env tick c.entered out c.cpu logical,
      ReportedInvocation run trace steps ∧ c.Scheduled env tick trace steps out logical := by
  obtain ⟨out, logical, run⟩ := run_from_loader env tick c.copies c.hash c.sha c.verifier
  obtain ⟨trace, steps, report⟩ := run.reports
  exact ⟨out, logical, trace, steps, run, report, scheduled_from_report c report⟩

private theorem scheduled_pair {linked : LinkLayout} (a b : Invocation linked)
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat) (same : PublicInput a.cpu b.cpu) :
    ∃ outA outB logicalA logicalB trace steps,
      a.Scheduled ea ta trace steps outA logicalA ∧ b.Scheduled eb tb trace steps outB logicalB := by
  obtain ⟨outA, logicalA, left⟩ := run_from_loader ea ta a.copies a.hash a.sha a.verifier
  obtain ⟨outB, logicalB, right⟩ := run_from_loader eb tb b.copies b.hash b.sha b.verifier
  obtain ⟨trace, steps, ra, rb⟩ := left.public_reports right same
  exact ⟨outA, outB, logicalA, logicalB, trace, steps, scheduled_from_report a ra, scheduled_from_report b rb⟩

theorem layout_equal (linked : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements linked) where
  reference := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, run, _, scheduled⟩ := run_scheduled c env tick
    refine ⟨out, logical, trace, steps, scheduled, run.result.status, ?_⟩
    unfold Invocation.Published
    cases result : reference (inputs c.cpu) with
    | invalidKey => exact run.result.badKey result
    | checked valid => exact run.result.validKey valid result
  abi := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, run, _, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, run.result.abi, run.system⟩
  memorySafety := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, run, report, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, report.within, run.ram, run.read_only⟩
  termination := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, _, report, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, report.budget⟩
  concurrency := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, _, report, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, report.race_free⟩
  publicTrace := scheduled_pair
  disclosure := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, run, _, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, run.result.badKey, run.result.validKey⟩
  timing := by
    intro a b ea eb ta tb cost same
    obtain ⟨outA, outB, logicalA, logicalB, trace, steps, left, right⟩ := scheduled_pair a b ea eb ta tb same
    exact ⟨outA, outB, logicalA, logicalB, trace, trace, steps, steps, left, right, rfl⟩
  effects := by
    intro c env tick
    obtain ⟨out, logical, trace, steps, run, _, scheduled⟩ := run_scheduled c env tick
    exact ⟨out, logical, trace, steps, scheduled, run.effects⟩

end Discv5.IDVerify.RISCV64

namespace RISCV64.discv5_id_verify

open Discv5.IDVerify.RISCV64 (layout_equal)

theorem equal : Discv5.Baseline.Equal requirements where
  reference layout := (layout_equal layout).reference
  abi layout := (layout_equal layout).abi
  memorySafety layout := (layout_equal layout).memorySafety
  termination layout := (layout_equal layout).termination
  concurrency layout := (layout_equal layout).concurrency
  publicTrace layout := (layout_equal layout).publicTrace
  disclosure layout := (layout_equal layout).disclosure
  timing layout := (layout_equal layout).timing
  effects layout := (layout_equal layout).effects

end RISCV64.discv5_id_verify
