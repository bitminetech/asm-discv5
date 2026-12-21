import ImportedProofs.Secp256k1Sign.InitProgress

namespace Discv5.Init

open Discv5.Baseline (Address)
open Crypto.Baseline (Region)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open RecordBuild (stateAt)
open RecordBuild.Change (Same window)

set_option maxHeartbeats 2000000

theorem key_space {sp : Address} {delta depth : Nat}
    (low : depth ≤ sp.toNat) (high : sp.toNat + delta + 2096 ≤ 2^64)
    {i : Nat} (lo : 65 ≤ i) (hi : i < 2096) :
    let p := sp + BitVec.ofNat 64 delta
    let a := p + BitVec.ofNat 64 i
    ¬ (⟨sp - BitVec.ofNat 64 depth,depth⟩ : Region).Contains a ∧
    ¬ (⟨p + 32,33⟩ : Region).Contains a := by
  dsimp only [Region.Contains]
  have sub : (sp - BitVec.ofNat 64 depth).toNat = sp.toNat - depth := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact low
  simp only [show (32 : Address).toNat = 32 from rfl,sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem packed_keys {n : Arm64.Memory} {p : Address} {c : Config} {d : Fn}
    (secret : ∀ i < 32, stateAt n p i = octet c.key.toArray i)
    (encoded : Encoded n (p+32) d) (blank : ∀ i < 2096, 65 ≤ i → stateAt n p i = 0) :
    Same (stateAt n p) (keys c d) := by
  apply keys_at secret _ blank
  exact fun i hi => (read_offset n p 32 i).trans (encoded.slice i hi)

end Discv5.Init
