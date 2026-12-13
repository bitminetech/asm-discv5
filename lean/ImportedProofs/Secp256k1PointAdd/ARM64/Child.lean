import ImportedProofs.Secp256k1PointAdd.ARM64.Code
import ImportedProofs.Secp256k1PointDouble.ARM64.Child

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

export Secp256k1PointDouble.ARM64 (childCode childInstructions childImage childSteps child_length
  child_decode FieldAccess ChildEffect child_effect)

def childProgram (base : BitVec 64) (op : Operation) : Arm64.Program :=
  childImage op (base + BitVec.ofNat 64 (childOffset op))

theorem childProgram_base (base : BitVec 64) (op : Operation) :
    (childProgram base op).base = base + BitVec.ofNat 64 (childOffset op) := by
  cases op <;> rfl

end Discv5.Imported.Secp256k1PointAdd.ARM64
