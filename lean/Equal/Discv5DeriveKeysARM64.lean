import Requirements.Discv5DeriveKeysARM64
import Proofs.Discv5DeriveKeysARM64AllRuns

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (borrow_accesses_race_free)

theorem layout_equal (layout : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements layout) := by
  constructor
  · intro c _ _ _ _ run
    have result := (c.every run).1
    exact ⟨result.code, result.success⟩
  · intro c _ _ _ _ run
    have result := (c.every run).1
    exact ⟨result.stack, result.registers, result.platform⟩
  · intro c _ _ _ _ run
    have result := c.every run
    exact ⟨result.2.2, result.1.shared⟩
  · intro c env tick
    obtain ⟨out, trace, run, _⟩ := c.complete env tick
    exact ⟨⟨out, trace, run⟩, fun _ _ r => ⟨(c.every r).2.1, (c.every r).1.live⟩⟩
  · intro c env _ _ _ run e hit step cpu
    exact borrow_accesses_race_free _ _ _ ((c.every run).2.2 e hit) (env.accesses step cpu trivial)
  · intro a b _ _ _ _ _ _ _ _ left right same
    exact a.public b left right same
  · intro c _ _ _ _ run
    have result := (c.every run).1
    exact ⟨result.failure, result.success⟩
  · intro a b _ _ _ _ _ _ _ _ cost left right same
    rw [a.public b left right same]
  · intro c _ _ _ _ run e hit
    exact ((c.every run).2.2 e hit).2.2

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

end Discv5.DeriveKeys.ARM64

namespace ARM64.discv5_derive_keys

theorem equal : Discv5.Baseline.Equal requirements :=
  Discv5.DeriveKeys.ARM64.requirements_iff.mpr Discv5.DeriveKeys.ARM64.layout_equal

#print axioms equal

end ARM64.discv5_derive_keys
