import ImportedProofs.Secp256k1LiftX.ARM64.Requirements
import ImportedProofs.Secp256k1LiftX.ARM64.StackBound

namespace Discv5.Imported.Secp256k1LiftX.ARM64

/-- Imported ARM64 lift_x contract under the native entry and peer requirements. -/
theorem baseline : firstReturnRequirements ∧ publicReturnRequirements ∧ stackRequirements :=
  ⟨first_return_contract, WrapperPublic.first_return_trace, stack_bound⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
