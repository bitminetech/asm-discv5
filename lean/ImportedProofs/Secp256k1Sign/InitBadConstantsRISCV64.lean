import ImportedProofs.Secp256k1Sign.InitBadBytesRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

variable {s : CPU}

open Crypto.Secp256k1.PublicKey.RISCV64 (constants input output)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (orderWords)

theorem Mounted.table_cells (m : Mounted s) (q : Addr) (inTable : (constants keyBase).Contains q) :
    s.mem.cells q = cpu.mem.cells q := by
  change 2132504 ≤ q.toNat ∧ q.toNat < 2132504 + 368 at inTable
  have low : q.toNat < total := by unfold total; omega
  have out : Outside cpu q := by
    intro j hj eq
    have same := congrArg BitVec.toNat eq
    change q.toNat = (917504#64 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega)] at same
    omega
  rw [m.cells q out low,m.bytes q (by omega) (by omega)]
  simp only [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.rawPerm,if_pos low]

theorem Mounted.stack_region (m : Mounted s) :
    Crypto.Secp256k1.PublicKey.RISCV64.frame s = ⟨916112,1392⟩ := by
  unfold Crypto.Secp256k1.PublicKey.RISCV64.frame
  erw [m.stack]
  rfl

theorem Mounted.input_region (m : Mounted s) : input s = ⟨131072,32⟩ := by
  unfold input
  erw [m.src]

theorem Mounted.output_region (m : Mounted s) : Crypto.Secp256k1.PublicKey.RISCV64.output s = ⟨917712,33⟩ := by
  unfold Crypto.Secp256k1.PublicKey.RISCV64.output
  erw [m.dst]

theorem Mounted.body (m : Mounted s) :
    Crypto.Secp256k1.PublicKey.RISCV64.Invocation keyBase s := by
  have valid : (constants keyBase).Valid := by unfold Region.Valid; decide +kernel
  have val (k : Nat) (h : k+32 ≤ 368) := read_limbs_on valid m.table_cells k h
  have first := val 0 (by decide)
  rw [BitVec.add_zero] at first
  refine ⟨m.pc,?_,?_,?_,?_,?_,?_,?_,m.read _ (by decide +kernel) (by decide +kernel),
    by decide +kernel,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,m.loaded,extent,
    fun r => ⟨aligned_image r,m.execute _ _ (Nat.le_add_right _ 2)⟩,geometry⟩
  · erw [m.stack]; decide
  · erw [m.stack]; decide
  · erw [m.link]; decide
  · rw [m.input_region]; exact m.read _ (by decide) (by decide)
  · rw [m.output_region]; exact m.write _ (by decide)
  · rw [m.stack_region]; exact m.read _ (by decide) (by decide)
  · rw [m.stack_region]; exact m.write _ (by decide)
  · rw [m.input_region,m.stack_region]; exact separated _ _ (by decide)
  · rw [m.output_region,m.stack_region]; exact separated _ _ (by decide)
  · rw [m.stack_region]; exact separated _ _ (by decide +kernel)
  · rw [m.input_region,m.output_region]; exact separated _ _ (by decide)
  · rw [m.output_region]; exact separated _ _ (by decide +kernel)
  · change readLimbs s.mem _ = orderWords
    rw [val 104 (by decide)]
    rfl
  · rw [val 208 (by decide)]; decide +kernel
  · rw [val 240 (by decide)]; decide +kernel
  · rw [first]; decide +kernel
  · rw [read_word_on valid m.table_cells 32 (by decide)]; decide +kernel
  · rw [val 40 (by decide)]; decide +kernel
  · rw [val 272 (by decide)]; decide +kernel
  · rw [val 336 (by decide)]; decide +kernel

end Discv5.Init.RISCV64.Example
