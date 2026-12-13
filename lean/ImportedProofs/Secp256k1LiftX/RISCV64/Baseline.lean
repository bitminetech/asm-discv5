import ImportedProofs.Secp256k1LiftX.RISCV64.Requirements

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

/-- Imported RISC-V lift_x contract for the linked Linux user-mode implementation. -/
theorem baseline : firstReturnRequirements ∧ publicReturnRequirements ∧ stackRequirements := by
  refine ⟨?_, native_public_return, native_stack⟩
  intro s c
  obtain ⟨events, bound, follows, prefixes, _⟩ := native_stack c
  exact ⟨events, bound, follows, prefixes⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
