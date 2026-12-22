import ImportedProofs.Secp256k1Sign.InitBadMemoryARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.Secp256k1.PublicKey.ARM64 (TableValues constants)

theorem order : readLimbs ram ((constants keyBase).base + 104#64) = orderWords := by
  rfl

theorem tables : TableValues keyBase cpu := by
  constructor <;> decide +kernel

open Crypto.P256.PointLoad (read_limbs_on read_word_on)

theorem constant_data {s : State}
    (cells : ∀ q, (constants keyBase).Contains q → s.mem.cells q = cpu.mem.cells q) :
    readLimbs s.mem ((constants keyBase).base + 104#64) = orderWords ∧
    TableValues keyBase s := by
  have valid : (constants keyBase).Valid := by unfold Crypto.Baseline.Region.Valid; decide +kernel
  have val (k : Nat) (h : k+32 ≤ 368) := read_limbs_on valid cells k h
  have first := val 0 (by decide)
  rw [BitVec.add_zero] at first
  refine ⟨(val 104 (by decide)).trans order,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [first]; exact tables.prime
  · exact (congrArg BitVec.toNat (read_word_on valid cells 32 (by decide))).trans tables.inverse
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 40 (by decide))).trans tables.unit
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 208 (by decide))).trans tables.x
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 240 (by decide))).trans tables.y
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 272 (by decide))).trans tables.coefficient
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 336 (by decide))).trans tables.exponent

end Discv5.Init.ARM64.Example
