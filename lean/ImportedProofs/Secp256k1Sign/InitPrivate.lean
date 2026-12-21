import ImportedProofs.Secp256k1Sign.InitKeySpace

namespace Discv5.Init

open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (ReadByte Same window)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

def SeparateKey (physical : Address → Address) (p : Address) :=
  ∀ i < 2096, 32 ≤ i → ∀ j < 32,
    physical (p + BitVec.ofNat 64 i) ≠ physical (p + BitVec.ofNat 64 j)

theorem separate_key (p : Address) : SeparateKey id p := by
  intro i hi lo j hj eq
  have a : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have b : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  simp only [id] at eq
  bv_omega

theorem Transfer.pack {c : Config} {d : Fn} {m n : Arm64.Memory}
    {p q : Address} {physical : Address → Address} {before after : ReadByte}
    (h : Transfer 32 physical before after p q)
    (encoded : Encoded m (p+32) d)
    (blank : ∀ i < 2096, 65 ≤ i → stateAt m p i = 0)
    (input : Slice m q 152 c.byte)
    (config : ∀ i < 32, window before q i = stateAt m q i)
    (old : Same (window before p) (stateAt m p))
    (data : Same (window after p) (stateAt n p))
    (sep : SeparateKey physical p) :
    Same (stateAt n p) (keys c d) ∧ Encoded n (p+32) d := by
  have frame (i : Nat) (hi : i < 2096) (lo : 32 ≤ i) : stateAt n p i = stateAt m p i :=
    (data i hi).symm.trans ((h.frame _ (sep i hi lo)).trans (old i hi))
  have kept := encoded.keep (n := n) (by
    intro i hi
    exact (read_offset n p 32 i).symm.trans
      ((frame (32 + i) (by omega) (by omega)).trans (read_offset m p 32 i)))
  refine ⟨packed_keys ?_ kept ?_,kept⟩
  · intro i hi
    exact (data i (by omega)).symm.trans
      ((h.bytes i hi).trans ((config i hi).trans (input.config_key i hi)))
  · intro i hi lo
    exact (frame i hi (by omega)).trans (blank i hi lo)

end Discv5.Init
