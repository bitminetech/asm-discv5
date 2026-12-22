import ImportedProofs.Secp256k1Sign.InitBadCodeRISCV64
import ImportedProofs.Secp256k1Sign.InitBadRegionsRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

theorem launch : Launch plan cpu config := by
  refine ⟨placed,?_,outside_save (b := 131072) (by decide) (by decide),isolation.config.stage⟩
  intro j hj
  change cpu.mem.read8 (131072#64 + BitVec.ofNat 64 j) = _
  rw [cpu_byte _ (by unfold total; rw [location (by omega)]; omega),location (by omega),contents,
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem pool : Pool cpu.mem.read8 args.pool := by
  intro j hj
  change j < 33 at hj
  change cpu.mem.read8 (2093872#64 + BitVec.ofNat 64 j) = _
  rw [cpu_byte _ (by unfold total; rw [location (by omega)]; omega),location (by omega),contents,
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,getElem!_pos labels j hj]

theorem off_table (j : Nat) (hj : j < labels.length) :
    Outside cpu (args.pool + BitVec.ofNat 64 j) :=
  outside_save (b := 2093872) (n := 33) (by decide) (by decide) j hj

theorem open_text : OpenText plan cpu :=
  ⟨initial_text,outside_save (b := 2097152) (n := 348) (by decide) (by decide),
    outside_key (b := 2097152) (n := 348) (by decide) (by decide)⟩

theorem aligned : ∀ e, Sail.BitVec.access (args.base + relative plan.link e) 0 = 0#1 := by
  intro e
  cases e <;> decide +kernel

theorem zero_bytes (j : Nat) (hj : j < Zero.RISCV64.image.length) :
    cpu.mem.read8 (2091968#64 + BitVec.ofNat 64 j) = Zero.RISCV64.image[j]! := by
  change j < 14 at hj
  rw [cpu_byte _ (by unfold total; rw [location (by omega)]; omega),location (by omega),contents,
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

end Discv5.Init.RISCV64.Example
