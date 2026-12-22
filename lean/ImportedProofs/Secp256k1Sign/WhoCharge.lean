import ImportedProofs.Secp256k1Sign.WhoControl

namespace Discv5.OnWhoareyou

/-- Instruction counts and the allowance derived from the entry to each call. -/
structure Charge where
  steps : Nat
  limit : Nat

def Charge.fixed (n : Nat) : Charge := ⟨n,n⟩

instance : Add Charge := ⟨fun a b => ⟨a.steps + b.steps,a.limit + b.limit⟩⟩

def Charge.Fits (a : Charge) := a.steps ≤ a.limit

theorem Charge.Fits.add {a b : Charge} (h : a.Fits) (g : b.Fits) : (a + b).Fits :=
  Nat.add_le_add h g

theorem Charge.fixed_fits (n : Nat) : (fixed n).Fits := Nat.le_refl _

end Discv5.OnWhoareyou
