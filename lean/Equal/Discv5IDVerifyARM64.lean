import Requirements.Discv5IDVerifyARM64

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported Discv5.Imported
open Crypto.Baseline (CallAccess borrow_accesses_race_free)

private theorem Invocation.run {layout : LinkLayout} (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Scheduled env tick trace out ∧ ScheduledResult layout c.cpu out ∧
      trace.length ≤ instructionBudget ∧
      ∀ e ∈ trace, CallAccess (callScope layout c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, trace, path, done, bound, first, grants⟩ :=
    c.entry.scheduledResult c.digest c.verifier c.continuationApart env tick
  exact ⟨out, trace, ⟨path, done.continuation, first⟩, done, bound, grants⟩

private theorem Invocation.public {layout : LinkLayout} (a b : Invocation layout)
    (envA : a.Environment) (envB : b.Environment) (tickA tickB : Nat) (same : PublicInput a.cpu b.cpu) :
    ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB := by
  obtain ⟨trace, outA, outB, runA, runB, returnA, returnB, firstA, firstB⟩ :=
    public_scheduled a.entry b.entry a.digest b.digest a.verifier b.verifier
      a.continuationApart b.continuationApart envA envB tickA tickB same
  exact ⟨outA, outB, trace, ⟨runA, returnA, firstA⟩, ⟨runB, returnB, firstB⟩⟩

theorem layout_equal (layout : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements layout) := by
  constructor
  · intro c env tick
    obtain ⟨out, trace, ran, result, _, _⟩ := c.run env tick
    exact ⟨out, trace, ran, result.status, result.word⟩
  · intro c env tick
    obtain ⟨out, trace, ran, result, _, _⟩ := c.run env tick
    exact ⟨out, trace, ran, result.stack, result.saved, result.platform⟩
  · intro c env tick
    obtain ⟨out, trace, ran, result, _, grants⟩ := c.run env tick
    exact ⟨out, trace, ran, grants, fun p read => result.shared p read (fun write => c.outputApart p write read)⟩
  · intro c env tick
    obtain ⟨out, trace, ran, result, bound, _⟩ := c.run env tick
    exact ⟨out, trace, ran, bound, result.live⟩
  · intro c env tick
    obtain ⟨out, trace, ran, _, _, grants⟩ := c.run env tick
    exact ⟨out, trace, ran, fun e found step cpu =>
      borrow_accesses_race_free _ _ _ (grants e found) (env.accesses step cpu trivial)⟩
  · exact Invocation.public
  · intro c env tick
    obtain ⟨out, trace, ran, result, _, _⟩ := c.run env tick
    refine ⟨out, trace, ran, result.invalid, fun verified h => ?_⟩
    rw [result.word, published, h]
    rfl
  · intro a b envA envB tickA tickB _ same
    obtain ⟨outA, outB, trace, first, second⟩ := a.public b envA envB tickA tickB same
    exact ⟨outA, outB, trace, trace, first, second, rfl⟩
  · intro c env tick
    obtain ⟨out, trace, ran, _, _, grants⟩ := c.run env tick
    exact ⟨out, trace, ran, fun e found => (grants e found).2.2⟩

theorem requirements_iff :
    Discv5.Baseline.Equal requirements ↔ ∀ layout, Discv5.Baseline.Equal (layoutRequirements layout) := by
  constructor
  · intro checked layout
    exact ⟨checked.reference layout, checked.abi layout, checked.memorySafety layout,
      checked.termination layout, checked.concurrency layout, checked.publicTrace layout,
      checked.disclosure layout, checked.timing layout, checked.effects layout⟩
  · intro checked
    exact ⟨fun layout => (checked layout).reference, fun layout => (checked layout).abi,
      fun layout => (checked layout).memorySafety, fun layout => (checked layout).termination,
      fun layout => (checked layout).concurrency, fun layout => (checked layout).publicTrace,
      fun layout => (checked layout).disclosure, fun layout => (checked layout).timing,
      fun layout => (checked layout).effects⟩

end Discv5.IDVerify.ARM64

namespace ARM64.discv5_id_verify

theorem equal : Discv5.Baseline.Equal requirements :=
  Discv5.IDVerify.ARM64.requirements_iff.mpr Discv5.IDVerify.ARM64.layout_equal

#print axioms equal

end ARM64.discv5_id_verify
