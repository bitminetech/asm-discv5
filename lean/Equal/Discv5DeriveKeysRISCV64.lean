import Requirements.Discv5DeriveKeysRISCV64

namespace Discv5.DeriveKeys.RISCV64

theorem layout_equal (layout : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements layout) := by
  constructor
  · intro c _ _ _ _ run
    obtain ⟨_, done, live⟩ := c.returns run
    exact ⟨(live.view.regs.gprs 10).trans (congrArg some done.outcome.result), c.published live done⟩
  · intro c _ _ _ _ run
    obtain ⟨_, done, live⟩ := c.returns run
    exact ⟨live.system, c.saved live done⟩
  · intro c _ _ _ _ run
    obtain ⟨_, done, live⟩ := c.returns run
    obtain ⟨log, recorded⟩ := c.every run
    exact ⟨live.frame, fun p seen away hit => c.kept live done p seen away (fun _ => hit),
      log, recorded, recorded.1.safe⟩
  · intro c env tick
    obtain ⟨steps, out, run, _⟩ := c.complete env tick
    exact ⟨⟨steps, out, run⟩, fun _ _ path => c.bound path⟩
  · intro c _ _ _ _ run
    obtain ⟨log, recorded⟩ := c.every run
    exact ⟨log, recorded, fun peer a hit => observation_disjoint (recorded.1.safe a hit) peer⟩
  · intro c d _ _ _ _ _ _ _ _ run other same
    obtain ⟨first, one⟩ := c.every run
    obtain ⟨second, two⟩ := d.every other
    exact ⟨⟨first, one, (c.public d one two same).symm ▸ two⟩,
      fun _ _ left right => c.public d left right same⟩
  · intro c _ _ _ _ run
    obtain ⟨_, done, live⟩ := c.returns run
    exact ⟨c.failure live done, c.published live done⟩
  · intro c d _ _ _ _ _ _ _ _ cost run other same
    obtain ⟨first, one⟩ := c.every run
    obtain ⟨second, two⟩ := d.every other
    have count := one.2.1.symm.trans ((congrArg Log.steps (c.public d one two same)).trans two.2.1)
    exact ⟨count, fun _ _ left right => by rw [count, c.public d left right same]⟩
  · intro c _ _ _ _ run
    obtain ⟨_, recorded⟩ := c.every run
    exact recorded.1.effects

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

end Discv5.DeriveKeys.RISCV64

namespace RISCV64.discv5_derive_keys

theorem equal : Discv5.Baseline.Equal requirements :=
  Discv5.DeriveKeys.RISCV64.requirements_iff.mpr Discv5.DeriveKeys.RISCV64.layout_equal

#print axioms equal

end RISCV64.discv5_derive_keys
