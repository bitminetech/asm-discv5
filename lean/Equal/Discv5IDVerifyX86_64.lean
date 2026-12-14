import Requirements.Discv5IDVerifyX86_64
import Proofs.Discv5IDVerifyX86TraceFrames
import Proofs.Discv5IDVerifyX86InvalidOutput

namespace Discv5.IDVerify.X86_64

open X86

private theorem run_scheduled {layout : LinkLayout} {base : Val} (c : Invocation layout base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace,
      ∃ _run : ObservedInvocation env base layout c.loader.caller c.loader.verifyAuthority
          (linkedSHA layout base) (linkedKeccak layout base)
          (shaRelocation layout) (keccakRelocation layout) tick c.cpu out trace,
        out.rip = Verify.returnPC c.cpu ∧ ∀ e ∈ trace, e.pc ≠ Verify.returnPC c.cpu := by
  obtain ⟨out, trace, run⟩ := observed_invocation (env := env) (tick := tick)
    c.loader.copies c.loader.hashCaller c.loader.hashLoader c.loader.verifyCaller
    c.loader.verifyLoader c.loader.resident c.loader.result
  exact ⟨out, trace, run, run.first_return c.continuationApart⟩

private theorem scheduled_pair {layout : LinkLayout} {base : Val} (a b : Invocation layout base)
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat) (same : PublicInput a.cpu b.cpu) :
    ∃ outA outB trace, a.Scheduled ea ta trace outA ∧ b.Scheduled eb tb trace outB := by
  obtain ⟨outA, outB, trace, left, right⟩ := a.loader.public_reports b.loader ea eb ta tb same
  exact ⟨outA, outB, trace, ⟨left, left.first_return a.continuationApart⟩,
    ⟨right, right.first_return b.continuationApart⟩⟩

theorem layout_equal (layout : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements layout) where
  reference := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, run.result.status, run.result.output⟩
  abi := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, run.result.stack, run.result.saved, run.result.platform⟩
  memorySafety := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, run.access, run.frame⟩
  termination := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, run.budget, run.result.alive⟩
  concurrency := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, run.raceFree⟩
  publicTrace := fun _ => scheduled_pair
  disclosure := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    refine ⟨out, trace, ⟨run, ret⟩, run.result.invalid, ?_⟩
    intro valid checked
    simpa [published, checked] using run.result.output
  timing := by
    intro base a b ea eb ta tb cost same
    obtain ⟨outA, outB, trace, left, right⟩ := scheduled_pair a b ea eb ta tb same
    exact ⟨outA, outB, trace, trace, left, right, rfl⟩
  effects := by
    intro base c env tick
    obtain ⟨out, trace, run, ret⟩ := run_scheduled c env tick
    exact ⟨out, trace, ⟨run, ret⟩, fun e _ => instruction_effects e⟩

end Discv5.IDVerify.X86_64

namespace X86_64.discv5_id_verify

open Discv5.IDVerify.X86_64 (layout_equal)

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

end X86_64.discv5_id_verify
