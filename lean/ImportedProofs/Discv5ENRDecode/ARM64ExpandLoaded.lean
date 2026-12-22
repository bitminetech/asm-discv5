import ImportedProofs.Discv5ENRDecode.ARM64ExpandSite
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMapping

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (codeLoaded_iff)

variable {b ret : BitVec 64} {m n : Memory}

theorem Constants.transfer (c : Constants b m) (valid : (image b).Valid)
    (same : ∀ a, (image b).Contains a → n.cells a = m.cells a) : Constants b n := by
  have word (i : Nat) (h : i + 8 ≤ 7056) :
      n.read64 (b + BitVec.ofNat 64 i) = m.read64 (b + BitVec.ofNat 64 i) :=
    read_word_on valid same i h
  have limbs (i : Nat) (h : i + 32 ≤ 7056) :
      readLimbs n (b + BitVec.ofNat 64 i) = readLimbs m (b + BitVec.ofNat 64 i) :=
    read_limbs_on valid same i h
  constructor
  · rw [limbs 6656 (by decide)]
    exact c.modulus
  · rw [word 6688 (by decide)]
    exact c.inverse
  · rw [limbs 6696 (by decide)]
    exact c.one
  · rw [limbs 6728 (by decide)]
    exact c.r2
  · rw [limbs 6960 (by decide)]
    exact c.seven
  · rw [limbs 7024 (by decide)]
    exact c.root
  · rw [limbs 6992 (by decide)]
    exact c.inversePower

structure Loaded (b ret : BitVec 64) (m : Memory) : Prop where
  alignment : b.toNat % 8 = 0
  reading : Crypto.AES128GCMAE.ARM64.Readable m (image b)
  code : ∀ i, (imagesAt b i).CodeLoaded m
  within : ∀ i j, j < (imagesAt b i).code.length →
    (image b).Contains ((imagesAt b i).base + BitVec.ofNat 64 j)
  literals : Constants b m
  continuation : ∀ i, (imagesAt b i).fetch ret = none

theorem Loaded.transfer (c : Loaded b ret m)
    (same : ∀ a, (image b).Contains a → n.cells a = m.cells a) : Loaded b ret n := by
  refine ⟨c.alignment, ⟨c.reading.valid, ?_⟩, ?_, c.within,
    c.literals.transfer c.reading.valid same, c.continuation⟩
  · intro a ha
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun j hj => by
      have : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        same a ha)).trans (c.reading.bytes a ha)
  · intro i
    obtain ⟨align, valid, checked⟩ := codeLoaded_iff.mp (c.code i)
    refine codeLoaded_iff.mpr ⟨align, valid, fun j hj => ?_⟩
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same _ (c.within i j hj)] using checked j hj

end Discv5.ENRDecode.ARM64.Expand
