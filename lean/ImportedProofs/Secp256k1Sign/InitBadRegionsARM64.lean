import ImportedProofs.Secp256k1Sign.InitBadMemoryARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.Baseline (Region)

def ClearOfKey (q : Address) :=
  q.toNat < 916192 ∨ 919664 ≤ q.toNat

theorem outside_key {b n : Nat} (fit : b+n ≤ 2^64)
    (away : b+n ≤ 916192 ∨ 919664 ≤ b) :
    OutsideKey plan (BitVec.ofNat 64 b) n := by
  have apart (i : Nat) (hi : i < n) : ClearOfKey (BitVec.ofNat 64 b + BitVec.ofNat 64 i) := by
    rw [ClearOfKey,location (by omega)]
    omega
  constructor
  · constructor
    intro i hi j hj eq
    have same := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 917568 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega
  · intro i hi
    have off := apart i hi
    unfold ClearOfKey at off
    change ¬ (916192 ≤ _ ∧ _ < 917504)
    omega
  · intro i hi
    have off := apart i hi
    unfold ClearOfKey at off
    change ¬ (917600 ≤ _ ∧ _ < 917633)
    omega

theorem outside_save {q : Address} (sep : q.toNat < 919664 ∨ 919760 ≤ q.toNat) :
    Outside cpu q := by
  change 96 ≤ (q - 919664#64).toNat
  rw [BitVec.toNat_sub]
  change 96 ≤ (2^64 - 919664 + q.toNat) % 2^64
  omega

theorem isolation : Isolation plan cpu := by
  refine ⟨outside_key (b := 131072) (by decide) (by decide),
    outside_key (b := 393216) (by decide) (by decide),?_,
    outside_key (b := 919664) (by decide) (by decide)⟩
  intro i hi
  apply outside_save
  change i < 245392 at hi
  change (BitVec.ofNat 64 393216 + BitVec.ofNat 64 i).toNat < 919664 ∨ _
  left
  rw [location (by omega)]
  omega

def tablePlan : TablePlan plan :=
  ⟨isolation.config.stage,(outside_key (b := 2093408) (n := labels.length)
    (by decide +kernel) (by decide +kernel)).stage⟩

theorem outside_output {b n : Nat} (fit : b+n ≤ 2^64) (away : 638608 ≤ b) :
    OutsideOutput plan (BitVec.ofNat 64 b) n := by
  constructor
  · intro i hi j hj eq
    have same := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 393216 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega
  · intro i hi j hj eq
    have same := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 395312 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega

end Discv5.Init.ARM64.Example
