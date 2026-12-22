import ImportedProofs.Secp256k1Sign.InitBadMemoryX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Crypto.Secp256k1.PublicKey.X86_64 (TableValues constants)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (orderWords)

def literals : Arm64.Memory := Arm64.Memory.ofFn (fun q => literal (q.toNat - 2131112))

theorem constant_data {s : Cpu}
    (bytes : ∀ q, (constants keyBase).Contains q → s.mem.read q = literal (q.toNat - 2131112)) :
    Crypto.P256.ModAdd.X86_64.readLimbs s.mem ((constants keyBase).base + 104#64) = orderWords ∧
    TableValues keyBase s := by
  have cells : ∀ q, (constants keyBase).Contains q →
      (byteView s.mem).cells q = literals.cells q := by
    intro q h
    simp only [byteView,literals,Arm64.Memory.ofFn,bytes q h]
  have valid : (constants keyBase).Valid := by unfold Crypto.Baseline.Region.Valid; decide +kernel
  have val (k : Nat) (h : k+32 ≤ 368) := read_limbs_on valid cells k h
  have first := val 0 (by decide)
  rw [BitVec.add_zero] at first
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change readLimbs (byteView s.mem) _ = _
    exact (val 104 (by decide)).trans (by rfl)
  · rw [first]; decide +kernel
  · rw [Crypto.X86_64.byteView_read64]
    exact (congrArg BitVec.toNat (read_word_on valid cells 32 (by decide))).trans (by decide +kernel)
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 40 (by decide))).trans (by decide +kernel)
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 208 (by decide))).trans (by decide +kernel)
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 240 (by decide))).trans (by decide +kernel)
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 272 (by decide))).trans (by decide +kernel)
  · exact (congrArg Crypto.P256.ModAdd.Words.value (val 336 (by decide))).trans (by decide +kernel)

end Discv5.Init.X86_64.Example
