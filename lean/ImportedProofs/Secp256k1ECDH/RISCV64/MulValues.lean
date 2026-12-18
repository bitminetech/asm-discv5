import ImportedProofs.Secp256k1ECDH.RISCV64.PrepareGrant
import ImportedProofs.Secp256k1PointMul.RISCV64.Geometry
import Proofs.Discv5DeriveKeysArithmetic

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Secp256k1PointMul.RISCV64 (scalarAt ValueAt)
open Crypto.RISCV64 (CPU Memory Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private theorem read_written (m : Memory) (p : Addr) (f : Nat → Addr) (n i : Nat)
    (bounds : i + 4 ≤ n) (fit : 8 * n < 2 ^ 64) :
    readLimbs (writeWords m p f n) (p + BitVec.ofNat 64 (8 * i)) =
      ⟨f i, f (i + 1), f (i + 2), f (i + 3)⟩ := by
  simp only [readLimbs, BitVec.add_assoc, ← BitVec.ofNat_add]
  have w0 := writeWords_word m p f n i (by omega) fit
  have w1 := writeWords_word m p f n (i + 1) (by omega) fit
  have w2 := writeWords_word m p f n (i + 2) (by omega) fit
  have w3 := writeWords_word m p f n (i + 3) (by omega) fit
  rw [Nat.mul_add] at w1 w2 w3
  rw [w0, w1, w2, w3]


set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem key_slot {s u : CPU} (state : Validated s u) :
    (regionSlice (stack s) 992 32).base = u.reg 2 := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem point_slot {s u : CPU} (state : Validated s u) :
    (regionSlice (stack s) 1024 96).base = u.reg 2 + 32#64 := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem prepare_outside {s u t : CPU} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t)
    (p : Addr) (away : ¬ (regionSlice (stack s) 992 32).Contains p) :
    t.mem.cells p = u.mem.cells p := by
  have valid := regionSlice_valid (stack s) 992 32 h.stackRead.extent
    (by change 992 + 32 ≤ 1392; decide)
  have far := caller_outside_delta _ valid p away
  rw [key_slot state] at far
  rw [call.memory]
  exact writeWords_outside _ _ _ _ _ far

theorem captured_point {s u t : CPU} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t)
    (off : Nat) (fits : off + 32 ≤ 96) :
    readLimbs t.mem (t.reg 12 + BitVec.ofNat 64 off) =
      readLimbs u.mem (u.reg 2 + 32#64 + BitVec.ofNat 64 off) := by
  have parent := h.stackRead.extent
  have valid := regionSlice_valid (stack s) 1024 96 parent (by change 1024 + 96 ≤ 1392; decide)
  have same (p : Addr) (hit : (regionSlice (stack s) 1024 96).Contains p) :
      t.mem.cells p = u.mem.cells p := by
    apply prepare_outside h state call
    exact fun key => regionSlices_disjoint _ _ _ _ _ parent (by decide)
      (by change 1024 + 96 ≤ 1392; decide) p ⟨key, hit⟩
  rw [call.source, ← point_slot state]
  exact Crypto.P256.ModPow.RISCV64.read_limbs_of_agreement _ _ (regionSlice _ off 32)
    (regionSlice_valid _ _ _ valid fits) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ valid fits p hit))

theorem captured_key {s u t : CPU} (state : Validated s u)
    (call : MulCall s.pc u t) : scalarAt t = (scalarWords s).value := by
  change (readLimbs t.mem (t.reg 11)).value = _
  rw [call.scalar, call.memory, ← state.key]
  have stored := read_written u.mem (u.reg 2) (captureWords u) 4 0 (by decide) (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at stored
  exact congrArg Words.value stored

end Discv5.Imported.Secp256k1ECDH.RISCV64
