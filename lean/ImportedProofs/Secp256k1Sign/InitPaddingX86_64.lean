import ImportedProofs.Secp256k1Sign.InitLimitsX86_64

namespace Discv5.Init.X86_64

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt)
open RecordBuild.Change (Same direct_unique)
open Crypto.ARM64.Imported (read8_write8)

set_option maxRecDepth 28000
set_option maxHeartbeats 2400000
attribute [local irreducible] Point.mul nodeId

theorem padding {m : Arm64.Memory} {p : BitVec 64} {c : Config} {d : Fn}
    (h : Same (stateAt m p) (keyed c d)) :
    Same (stateAt (shortStores m p c) p) (limitFields (keyed c d) c) := by
  have a := store h 104 (by decide) c.seq.toBitVec
  have b := store a 2056 (by decide) c.bucketLimit.toBitVec
  have e := store b 2064 (by decide) c.tableLimit.toBitVec
  have f := store e 2072 (by decide) (clamp c.subnet4.toBitVec 32)
  have g := store f 2080 (by decide) (clamp c.subnet6.toBitVec 128)
  intro i hi
  have old := g i hi
  rw [stateAt,shortStores,read8_write8]
  by_cases eq : i = 2088
  · subst i
    rw [if_pos (show p + 2088#64 = p + 2088 from rfl),limitFields,put,if_pos (by decide),flag_short _ _ (by decide),if_pos rfl]
  · have ne : p + BitVec.ofNat 64 i ≠ p + 2088 := fun same =>
      eq (direct_unique p i hi 2088 (by decide) same)
    rw [if_neg ne,limitFields,put]
    unfold stateAt at old
    unfold throughIPv6 throughIPv4 throughTable throughBucket throughSeq
    refine old.trans ?_
    split
    · rw [flag_short _ _ (by omega),if_neg (by omega)]
      simp only [put,keyed]
      repeat' rw [if_neg (by omega)]
    · rfl

end Discv5.Init.X86_64
