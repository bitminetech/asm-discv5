import ImportedProofs.Secp256k1ECDH.ARM64.PrepareGrant
import ImportedProofs.Secp256k1PointMul.ARM64.Geometry
import Proofs.Discv5DeriveKeysArithmetic

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Secp256k1PointMul.ARM64 (scalarAt ValueAt)
open Arm64 (State Memory)
open Crypto.ARM64.Linked (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)

private theorem read_written (m : Memory) (p : Word) (f : Nat → Word) (n i : Nat)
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

theorem key_slot {s u : State} (state : Validated s u) :
    (regionSlice (stack s) 928 32).base = u.sp := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem point_slot {s u : State} (state : Validated s u) :
    (regionSlice (stack s) 960 96).base = u.sp + 32#64 := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem prepare_outside {s u t : State} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t)
    (p : Word) (away : ¬ (regionSlice (stack s) 928 32).Contains p) :
    t.mem.cells p = u.mem.cells p := by
  have valid := regionSlice_valid (stack s) 928 32 h.stackGrant.toReadable.valid
    (by change 928 + 32 ≤ 1312; decide)
  have far := caller_outside_delta _ valid p away
  rw [key_slot state] at far
  rw [call.memory]
  exact writeWords_outside _ _ _ _ _ far

theorem captured_point {s u t : State} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t)
    (off : Nat) (fits : off + 32 ≤ 96) :
    readLimbs t.mem (t.readReg64 .x2 + BitVec.ofNat 64 off) =
      readLimbs u.mem (u.sp + 32#64 + BitVec.ofNat 64 off) := by
  have parent := h.stackGrant.toReadable.valid
  have valid := regionSlice_valid (stack s) 960 96 parent (by change 960 + 96 ≤ 1312; decide)
  have same (p : Word) (hit : (regionSlice (stack s) 960 96).Contains p) :
      t.mem.cells p = u.mem.cells p := by
    apply prepare_outside h state call
    exact fun key => regionSlices_disjoint _ _ _ _ _ parent (by decide)
      (by change 960 + 96 ≤ 1312; decide) p ⟨key, hit⟩
  rw [call.source, ← point_slot state]
  exact Crypto.P256.PointLoad.read_limbs_on valid same off fits

theorem captured_key {s u t : State} (state : Validated s u)
    (call : MulCall s.pc u t) : scalarAt t = (scalarWords s).value := by
  change (readLimbs t.mem (t.readReg64 .x1)).value = _
  rw [call.scalar, call.memory, ← state.key]
  have stored := read_written u.mem u.sp (wordAt (limbs u)) 4 0 (by decide) (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at stored
  exact congrArg Words.value stored

end Discv5.Imported.Secp256k1ECDH.ARM64
