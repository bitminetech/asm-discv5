import ImportedProofs.Secp256k1LiftX.X86_64.StackSafety

namespace Discv5.Imported.Secp256k1LiftX.X86_64

/-- Imported x86-64 lift_x contract for the common native ELF, Mach-O and PE implementation. -/
theorem baseline : firstReturnRequirements ∧ publicReturnRequirements ∧ stackRequirements :=
  ⟨bounded_first_return, shared_public_return, native_stack⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
