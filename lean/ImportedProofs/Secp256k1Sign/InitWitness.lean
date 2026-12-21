import ImportedProofs.Secp256k1Sign.InitPublic

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open RecordBuild.Change (StateBytes)

set_option maxRecDepth 28000
set_option maxHeartbeats 1800000
attribute [local irreducible] Point.mul RecordBuild.build

/-- Changing the entropy alone never changes any of the permitted releases,
including on a bounded signing failure. -/
theorem Public.entropy (c : Config) (fresh : Vector UInt8 32) :
    Public c { c with entropy := fresh } := by
  let b := { c with entropy := fresh }
  have eq : b.scalar = c.scalar := rfl
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,?_,?_⟩
  all_goals
    unfold reference
    rw [show ({c with entropy := fresh} : Config).scalar = c.scalar from eq]
    cases c.scalar with
    | none => rfl
    | some d =>
      have input : ({c with entropy := fresh} : Config).record d = c.record d := rfl
      simp only [input]
      all_goals cases (Imported.Secp256k1Sign.Supplier.report (RecordBuild.build (c.record d) d)).2 <;> rfl

def invalidExample (x : UInt8) : Config :=
  ⟨Vector.replicate 32 x,1,Vector.replicate 32 x,0,0,0,Vector.replicate 16 0,0,0,0,0,0⟩

/-- The public relation admits different private-key bytes, as well as
different entropy. Both rejected inputs preserve every caller byte. -/
theorem invalid_examples :
    ∃ a b : Config, a.Valid ∧ b.Valid ∧ Public a b ∧ a.byte 0 ≠ b.byte 0 ∧
      a.byte 40 ≠ b.byte 40 ∧ reference a = (2,none) ∧ reference b = (2,none) ∧
      ∀ m : StateBytes, output a m = m ∧ output b m = m := by
  let a := invalidExample 0
  let b := invalidExample 255
  have ha : a.scalar = none := by apply scalar_none.mpr; unfold Imported.Secp256k1PublicKey.validScalar; decide +kernel
  have hb : b.scalar = none := by apply scalar_none.mpr; unfold Imported.Secp256k1PublicKey.validScalar; decide +kernel
  have ra : reference a = (2,none) := by rw [reference,ha]
  have rb : reference b = (2,none) := by rw [reference,hb]
  refine ⟨a,b,?_,?_,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩,?_,?_,ra,rb,?_⟩
  · exact ⟨by decide,by simp [a,invalidExample]⟩
  · exact ⟨by decide,by simp [b,invalidExample]⟩
  · rw [ra,rb]
  · rw [Config.keyResult,Config.keyResult,ha,hb]
  · rw [ra,rb]
  · rw [ra,rb]
  · decide +kernel
  · decide +kernel
  · intro m
    simp only [output,ra,rb,and_self]

end Discv5.Init
