import ImportedProofs.Discv5OnHandshake.PublicPlan

namespace Discv5.OnHandshake
open EthLibIdentity.Networking.Discv5 (SessionKeys)

/-- The abstract key parameter of the decryption and dispatch models is
    uniquely determined by the selected challenge and derivation. -/
def UsesKey (i : Input) (k : SessionKeys) : Prop :=
  ∃ j, (probe i).selected = some j ∧ DeriveKeys.reference (derivation i j) = some k

theorem UsesKey.unique {i : Input} {k r : SessionKeys} (a : UsesKey i k) (b : UsesKey i r) :
    k = r := by
  obtain ⟨j,found,left⟩ := a
  obtain ⟨n,hit,right⟩ := b
  cases Option.some.inj (found.symm.trans hit)
  exact Option.some.inj (left.symm.trans right)

end Discv5.OnHandshake
