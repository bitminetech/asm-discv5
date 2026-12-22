import ImportedProofs.Secp256k1Sign.InitBadPlanRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

theorem outside_save {b n : Nat} (fit : b+n ≤ 4194304) (off : b+n ≤ 917504 ∨ 917608 ≤ b)
    (i : Nat) (hi : i < n) : Outside cpu (BitVec.ofNat 64 b + BitVec.ofNat 64 i) := by
  intro j hj eq
  have same := congrArg BitVec.toNat eq
  change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = (917504#64 + BitVec.ofNat 64 j).toNat at same
  rw [location (by omega),location (by omega)] at same
  omega

theorem outside_key {b n : Nat} (fit : b+n ≤ 4194304)
    (sep : b+n ≤ 916112 ∨ (917504 ≤ b ∧ b+n ≤ 917680) ∨ 919776 ≤ b) :
    OutsideKey plan (BitVec.ofNat 64 b) n := by
  refine ⟨outside_stage fit (by omega),?_,?_⟩
  · intro i hi
    change ¬ (916112 ≤ (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat ∧
      (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat < 917504)
    rw [location (by omega)]
    omega
  · intro i hi
    change ¬ (917712 ≤ (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat ∧
      (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat < 917745)
    rw [location (by omega)]
    omega

theorem isolation : Isolation plan cpu :=
  ⟨outside_key (b := 131072) (by decide) (by decide),
    outside_key (b := 393216) (by decide) (by decide),
    outside_save (b := 393216) (by decide) (by decide),
    outside_key (b := 917504) (by decide) (by decide)⟩

theorem outside_output {b n : Nat} (fit : b+n ≤ 4194304) (away : 638608 ≤ b) :
    OutsideOutput plan (BitVec.ofNat 64 b) n := by
  refine ⟨visible fit,?_,?_⟩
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


end Discv5.Init.RISCV64.Example
