import ImportedProofs.Secp256k1ECDH.ARM64.MulValues

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Secp256k1LiftX.ARM64 (returnedPoint LimbSlot outputRegion)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointDouble (prime prime_positive Valid montgomeryPoint)
open Secp256k1LiftX (ProjectivePoint)
open Secp256k1PointMul.ARM64 (ValueAt pointAt Reduced scalarAt)
open Discv5.DeriveKeys (encodedPeer)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
attribute [local irreducible] liftState

structure MulValues (s t : State) (p : ProjectivePoint) : Prop where
  scalar : scalarAt t = (scalarWords s).value
  reduced : Reduced t.mem (Secp256k1PointMul.ARM64.source t).base
  point : pointAt t.mem (Secp256k1PointMul.ARM64.source t).base = encodedPeer p
  valid : Valid (pointAt t.mem (Secp256k1PointMul.ARM64.source t).base)

theorem mul_values {s u t : State} {p : ProjectivePoint}
    (h : Entry s) (state : Validated s u) (call : MulCall s.pc u t)
    (lift : peerPoint s = some p) : MulValues s t p := by
  let m := Secp256k1LiftX.montgomeryPoint p
  have coords := state.point p lift
  have original : (liftState s).readReg64 .x0 = u.sp + 32#64 := by
    rw [h.liftRegisters.work, h.liftRegisters.sp, state.sp]
  simp only [returnedPoint, LimbSlot.contents, LimbSlot.region, regionSlice, outputRegion,
    original, BitVec.add_zero] at coords
  have low := captured_point h state call 0 (by decide)
  simp only [BitVec.add_zero] at low
  have mid := captured_point h state call 32 (by decide)
  have high := captured_point h state call 64 (by decide)
  have x : ValueAt t.mem (Secp256k1PointMul.ARM64.source t).base = m.x := by
    change ValueAt t.mem (t.readReg64 .x2) = _
    exact (congrArg (·.value) low).trans (congrArg ProjectivePoint.x coords)
  have y : ValueAt t.mem ((Secp256k1PointMul.ARM64.source t).base + 32#64) = m.y := by
    change ValueAt t.mem (t.readReg64 .x2 + 32#64) = _
    exact (congrArg (·.value) mid).trans (congrArg ProjectivePoint.y coords)
  have z : ValueAt t.mem ((Secp256k1PointMul.ARM64.source t).base + 64#64) = m.z := by
    change ValueAt t.mem (t.readReg64 .x2 + 64#64) = _
    exact (congrArg (·.value) high).trans (congrArg ProjectivePoint.z coords)
  have point : pointAt t.mem (Secp256k1PointMul.ARM64.source t).base = encodedPeer p := by
    let q := (Secp256k1PointMul.ARM64.source t).base
    change montgomeryPoint (ValueAt t.mem q) (ValueAt t.mem (q + 32#64)) (ValueAt t.mem (q + 64#64)) = _
    rw [x, y, z]
    rfl
  refine ⟨captured_key state call, ⟨?_, ?_, ?_⟩, point, ?_⟩
  · exact x.trans_lt (Nat.mod_lt _ prime_positive)
  · exact y.trans_lt (Nat.mod_lt _ prime_positive)
  · exact z.trans_lt (Nat.mod_lt _ prime_positive)
  · rw [point]
    exact (Secp256k1Verify.lift_valid lift).1

end Discv5.Imported.Secp256k1ECDH.ARM64
