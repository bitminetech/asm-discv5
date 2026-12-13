import ImportedProofs.Secp256k1Verify.ARM64.PointGeometry
import ImportedProofs.Secp256k1Verify.ARM64.Setup

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Secp256k1PointDouble (FieldElement Point Valid)
open Secp256k1PointAdd.ARM64 (pointAt ValueAt)
open Secp256k1LiftX (ProjectivePoint montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint LimbSlot outputRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

structure PointFrame (s t u : State) (workStart workLen outStart outLen : Nat) : Prop where
  workFit : workStart + workLen ≤ 928
  outputFit : outStart + outLen ≤ 832
  memory : ∀ p, ¬ (regionSlice (stack s) workStart workLen).Contains p →
    ¬ (localSlot s outStart outLen).Contains p → u.mem.cells p = t.mem.cells p

theorem Entry.afterPoint {s t u : State} {start len dst size : Nat} (h : Entry s)
    (before : BodyFrame s t) (frame : PointFrame s t u start len dst size) : BodyFrame s u := by
  apply before.transfer
  intro p guard
  have valid := h.stackGrant.toReadable.valid
  have workFit : start + len ≤ 1856 := by have fit := frame.workFit; omega
  apply frame.memory
  · intro inside
    rcases guard with saved | outside
    · exact regionSlices_disjoint _ start len 1760 96 valid (by have fit := frame.workFit; omega)
        (by decide : 1760 + 96 ≤ 1856) p ⟨inside, spilled_slice s ▸ saved⟩
    · exact outside (regionSlice_inside _ _ _ valid workFit p inside)
  · intro inside
    rcases guard with saved | outside
    · exact regionSlices_disjoint _ (928 + dst) size 1760 96 valid (by have fit := frame.outputFit; omega)
        (by decide : 1760 + 96 ≤ 1856) p ⟨inside, spilled_slice s ▸ saved⟩
    · exact outside (h.localSlotInside dst size frame.outputFit p inside)

theorem Entry.pointFrameKeeps {s t u : State} {start len dst size : Nat} (h : Entry s)
    (frame : PointFrame s t u start len dst size) (off n : Nat) (fit : off + n ≤ 832)
    (apart : off + n ≤ dst ∨ dst + size ≤ off) (p : Word) (inside : (localSlot s off n).Contains p) :
    u.mem.cells p = t.mem.cells p := by
  have valid := h.stackGrant.toReadable.valid
  apply frame.memory
  · intro overlap
    exact regionSlices_disjoint _ start len (928 + off) n valid (by have fit := frame.workFit; omega)
      (by change 928 + off + n ≤ 1856; omega) p ⟨overlap, inside⟩
  · intro overlap
    rcases apart with prior | after
    · exact regionSlices_disjoint _ (928 + off) n (928 + dst) size valid (by omega)
        (by change 928 + dst + size ≤ 1856; have good := frame.outputFit; omega) p ⟨inside, overlap⟩
    · exact regionSlices_disjoint _ (928 + dst) size (928 + off) n valid (by omega)
        (by change 928 + off + n ≤ 1856; omega) p ⟨overlap, inside⟩

theorem Entry.pointSlotKeeps {s t u : State} (h : Entry s) (sp : t.sp = s.sp - 928#64)
    (stackSame : u.sp = t.sp) (off : Nat) (fit : off + 96 ≤ 832)
    (same : ∀ p, (localSlot s off 96).Contains p → u.mem.cells p = t.mem.cells p) :
    pointAt u.mem (u.sp + BitVec.ofNat 64 off) = pointAt t.mem (t.sp + BitVec.ofNat 64 off) ∧
      (Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + BitVec.ofNat 64 off) → Secp256k1PointMul.ARM64.Reduced u.mem (u.sp + BitVec.ofNat 64 off)) := by
  have eq := Secp256k1PointMul.ARM64.point_equal (h.localSlotValid off 96 fit) (by rfl) same
  have ref := Secp256k1PointMul.ARM64.reduced_equal (h.localSlotValid off 96 fit)
    (by rfl) same
  rw [local_slot_base sp] at eq ref
  rw [stackSame]
  exact ⟨eq, ref⟩

theorem Entry.keyLimbValues {s t : State} {p : ProjectivePoint} (h : Entry s)
    (sp : t.sp = s.sp - 928#64) (accepted : returnedPoint (liftState s) t = montgomeryPoint p) :
    ValueAt t.mem t.sp = (montgomeryPoint p).x ∧
    ValueAt t.mem (t.sp + 32#64) = (montgomeryPoint p).y ∧
    ValueAt t.mem (t.sp + 64#64) = (montgomeryPoint p).z := by
  have addr : (liftState s).readReg64 .x0 = t.sp :=
    h.liftRegisters.output.trans (h.liftRegisters.stack.trans sp.symm)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, outputRegion, regionSlice,
      BitVec.add_zero, addr, ValueAt] using congrArg ProjectivePoint.x accepted
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, outputRegion, regionSlice,
      addr, ValueAt] using congrArg ProjectivePoint.y accepted
  · simpa only [returnedPoint, LimbSlot.contents, LimbSlot.region, outputRegion, regionSlice,
      addr, ValueAt] using congrArg ProjectivePoint.z accepted

theorem Entry.pointGenerators {s ready out : State} {p : ProjectivePoint} (h : Entry s)
    (prepared : Prepared s ready p) (computed : ComputedScalars s ready out (inputR s) (inputS s) (inputHash s))
    (curve : CurveConstants s) :
    pointAt out.mem (out.sp + 96#64) = generatorProjective ∧ Secp256k1PointMul.ARM64.Reduced out.mem (out.sp + 96#64) ∧
    ∃ q : Point FieldElement,
      pointAt out.mem out.sp = q ∧
      q = Secp256k1PointDouble.montgomeryPoint (montgomeryPoint p).x (montgomeryPoint p).y (montgomeryPoint p).z ∧
      Secp256k1PointMul.ARM64.Reduced out.mem out.sp := by
  have stackSame := computed.stack.trans prepared.state.stack.symm
  have remains (off : Nat) (fit : off + 96 ≤ 192) q (inside : (localSlot s off 96).Contains q) :=
    computed.points q (regionSlice_subset _ (928 + off) 96 928 192 h.stackGrant.toReadable.valid
      (by omega) (by omega) (by decide : 928 + 192 ≤ 1856) q inside)
  have gen := h.pointSlotKeeps prepared.state.stack stackSame 96 (by decide) (remains 96 (by decide))
  have key := h.pointSlotKeeps prepared.state.stack stackSame 0 (by decide) (remains 0 (by decide))
  obtain ⟨x, y, z⟩ := h.keyLimbValues prepared.state.stack prepared.key
  have gx : ValueAt ready.mem (ready.sp + 96#64) =
      0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097 := prepared.generatorX.trans curve.gx
  have gy : ValueAt ready.mem (ready.sp + 96#64 + 32#64) =
      0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2 := by
    rw [BitVec.add_assoc]
    exact prepared.generatorY.trans curve.gy
  have gz : ValueAt ready.mem (ready.sp + 96#64 + 64#64) = 0x1000003d1 := by
    rw [BitVec.add_assoc]
    exact prepared.generatorZ
  have genReduced : Secp256k1PointMul.ARM64.Reduced ready.mem (ready.sp + 96#64) :=
    ⟨(by change ValueAt ready.mem (ready.sp + 96#64) < _; rw [gx]; decide +kernel),
      (by change ValueAt ready.mem ((ready.sp + 96#64) + 32#64) < _; rw [gy]; decide +kernel),
      (by change ValueAt ready.mem ((ready.sp + 96#64) + 64#64) < _; rw [gz]; decide +kernel)⟩
  have generatorCorrect : pointAt ready.mem (ready.sp + 96#64) = generatorProjective := by
    rw [pointAt, gx, gy, gz]
    exact generator_bytes
  have reduced (n : Nat) : Crypto.P256.ModPow.encodeMont Secp256k1LiftX.prime n < Secp256k1PointDouble.prime :=
    Nat.mod_lt _ Secp256k1LiftX.prime_pos
  have keyReduced : Secp256k1PointMul.ARM64.Reduced ready.mem ready.sp :=
    ⟨(by change ValueAt ready.mem ready.sp < _; rw [x]; exact reduced p.x),
      (by change ValueAt ready.mem (ready.sp + 32#64) < _; rw [y]; exact reduced p.y),
      (by change ValueAt ready.mem (ready.sp + 64#64) < _; rw [z]; exact reduced p.z)⟩
  have keyCorrect : pointAt ready.mem ready.sp =
      Secp256k1PointDouble.montgomeryPoint (montgomeryPoint p).x (montgomeryPoint p).y (montgomeryPoint p).z := by
    rw [pointAt, x, y, z]
  obtain ⟨keyEq, keySmall⟩ := key
  simp only [BitVec.add_zero] at keyEq keySmall
  exact ⟨gen.1.trans generatorCorrect, gen.2 genReduced, _, keyEq.trans keyCorrect, rfl, keySmall keyReduced⟩

end Discv5.Imported.Secp256k1Verify.ARM64
