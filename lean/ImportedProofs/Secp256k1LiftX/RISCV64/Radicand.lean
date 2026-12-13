import ImportedProofs.Secp256k1LiftX.RISCV64.WorkingState

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)

structure Constants (s : CPU) : Prop where
  modulus : (readLimbs s.mem (multiplierConfig s).base).value = prime
  inverse : (s.mem.read64 ((multiplierConfig s).base + 32#64)).toNat = 0xd838091dd2253531
  r2 : ((FieldSlot.image 0x10b0).contents s s).value = 0x1000007a2000e90a1
  seven : ((FieldSlot.image 0x1198).contents s s).value = 0x700001ab7
  one : ((FieldSlot.image 0x1090).contents s s).value = 0x1000003d1
  exponent : ((FieldSlot.image 0x11d8).contents s s).value = sqrtExponent

def encodedX (s : CPU) : CPU := FieldSite.encode.fieldAfter (readyToEncode s)
def squaredX (s : CPU) : CPU := FieldSite.squareX.fieldAfter (encodedX s)
def cubedX (s : CPU) : CPU := FieldSite.cube.fieldAfter (squaredX s)
def computedRadicand (s : CPU) : CPU := FieldSite.radicand.fieldAfter (cubedX s)

def radicandTrace (s : CPU) : List (List Access) :=
  startTrace s ++
    FieldSite.encode.call.fieldEvents FieldSite.encode.op (readyToEncode s) ++
    FieldSite.squareX.call.fieldEvents FieldSite.squareX.op (encodedX s) ++
    FieldSite.cube.call.fieldEvents FieldSite.cube.op (squaredX s) ++
    FieldSite.radicand.call.fieldEvents FieldSite.radicand.op (cubedX s)

structure FieldPointers (s t : CPU) (site : CallSite) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 site.startOffset
  stack : t.reg 2 = s.reg 2 - 304#64
  output : t.reg 9 = s.reg 10
  pool : t.reg 27 = s.pc + 0x1068#64

structure RadicandReady (s : CPU) : Prop where
  state : WorkingState s (computedRadicand s) (radicandTrace s)
  pc : (computedRadicand s).pc = s.pc + BitVec.ofNat 64 CallSite.candidate.startOffset
  parity : (computedRadicand s).reg 19 = (tagInput s).zeroExtend 64
  x : (FieldSlot.x.contents s (computedRadicand s)).value = encodeMont prime (coordinateInput s).value
  value : ((FieldSlot.work 240).contents s (computedRadicand s)).value =
    encodeMont prime (rhs (coordinateInput s).value)

  encode : FieldPointers s (readyToEncode s) .encode
  square : FieldPointers s (encodedX s) .squareX
  cube : FieldPointers s (squaredX s) .cube
  add : FieldPointers s (cubedX s) .radicand

theorem EntryResources.x_inside {s : CPU} (c : EntryResources s) :
    ∀ p, (FieldSlot.x.region s).Contains p → (outputAt s).Contains p := by
  have same : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by
    simp [FieldSlot.region, regionSlice, outputAt]
  rw [same]
  exact regionSlice_inside _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)

private theorem keep_x {s before : CPU} (c : EntryResources s) {k : FieldSite}
    (effect : FieldOutcome k s before) (inStack : k.result = .work 240) :
    FieldSlot.x.contents s (k.fieldAfter before) = FieldSlot.x.contents s before := by
  apply effect.keeps_slot
  · have same : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by
      simp [FieldSlot.region, regionSlice, outputAt]
    rw [same]
    exact regionSlice_valid _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)
  · exact disjoint_subsets c.stackOutput
      (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide)) c.x_inside
  · rw [inStack]
    exact disjoint_subsets c.stackOutput
      (regionSlice_inside _ 240 32 c.stackRead.extent (by change 272 ≤ 512; decide)) c.x_inside

private theorem mBound (n : Nat) : encodeMont prime n < prime := Nat.mod_lt _ prime_pos

attribute [local irreducible] FieldSite.fieldAfter readyToEncode

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem compute_radicand {s : CPU} (c : EntryResources s) (constants : Constants s)
    (tag : recognizedTag (tagInput s)) (range : (coordinateInput s).value < prime) : RadicandReady s := by
  have start := c.start tag constants.modulus range
  have state := start.working c
  let x := (coordinateInput s).value
  have raw : ((FieldSlot.work 208).contents s (readyToEncode s)).value = x := by
    change (readLimbs (readyToEncode s).mem (FieldSlot.region s (.work 208)).base).value = x
    rw [start.memory, read_written]
  have r2 : ((FieldSlot.image 0x10b0).contents s (readyToEncode s)).value = 0x1000007a2000e90a1 := by
    rw [state.image_limbs c 0x10b0 (by change 0x10b0 + 32 ≤ 0x11f8; decide), constants.r2]
  have encode := state.run_field c .encode start.pc constants.modulus constants.inverse
    (show ((FieldSlot.work 208).contents s (readyToEncode s)).value < prime from raw ▸ range)
    (show ((FieldSlot.image 0x10b0).contents s (readyToEncode s)).value < prime from by rw [r2]; decide +kernel)
  have xMont : (FieldSlot.x.contents s (encodedX s)).value = encodeMont prime x := by
    have result := encode.value
    change (FieldSlot.x.contents s (encodedX s)).value = multiply
      ((FieldSlot.work 208).contents s (readyToEncode s)).value
      ((FieldSlot.image 0x10b0).contents s (readyToEncode s)).value at result
    rw [result, raw, r2, encode_input x range]
  have afterEncode := state.after_field c encode
  have xSmall : (FieldSlot.x.contents s (encodedX s)).value < prime := xMont ▸ mBound x
  have square := afterEncode.run_field c .squareX encode.pc constants.modulus constants.inverse xSmall xSmall
  have squareMont : ((FieldSlot.work 240).contents s (squaredX s)).value =
      encodeMont prime (x * x) := by
    have result := square.value
    change ((FieldSlot.work 240).contents s (squaredX s)).value = multiply
      (FieldSlot.x.contents s (encodedX s)).value (FieldSlot.x.contents s (encodedX s)).value at result
    rw [result, xMont, encode_mul]
  have xAfterSquare : (FieldSlot.x.contents s (squaredX s)).value = encodeMont prime x := by
    rw [show FieldSlot.x.contents s (squaredX s) = _ from keep_x c square rfl, xMont]
  have afterSquare := afterEncode.after_field c square
  have cube := afterSquare.run_field c .cube square.pc constants.modulus constants.inverse
    (show ((FieldSlot.work 240).contents s (squaredX s)).value < prime from squareMont ▸ mBound _)
    (show (FieldSlot.x.contents s (squaredX s)).value < prime from xAfterSquare ▸ mBound _)
  have cubeMont : ((FieldSlot.work 240).contents s (cubedX s)).value =
      encodeMont prime (x * x * x) := by
    have result := cube.value
    change ((FieldSlot.work 240).contents s (cubedX s)).value = multiply
      ((FieldSlot.work 240).contents s (squaredX s)).value (FieldSlot.x.contents s (squaredX s)).value at result
    rw [result, squareMont, xAfterSquare, encode_mul]
  have afterCube := afterSquare.after_field c cube
  have seven : ((FieldSlot.image 0x1198).contents s (cubedX s)).value = encodeMont prime 7 := by
    have kept : (FieldSlot.image 0x1198).contents s (cubedX s) = _ :=
      afterCube.image_limbs c 0x1198 (by change 0x1198 + 32 ≤ 0x11f8; decide)
    rw [kept,
      constants.seven, montgomery_seven]
  have add := afterCube.run_field c .radicand cube.pc constants.modulus constants.inverse
    (show ((FieldSlot.work 240).contents s (cubedX s)).value < prime from cubeMont ▸ mBound _)
    (show ((FieldSlot.image 0x1198).contents s (cubedX s)).value < prime from seven ▸ mBound _)
  refine ⟨afterCube.after_field c add, add.pc, ?_, ?_, ?_,
    ⟨start.pc, state.stack, state.output, state.pool⟩,
    ⟨encode.pc, afterEncode.stack, afterEncode.output, afterEncode.pool⟩,
    ⟨square.pc, afterSquare.stack, afterSquare.output, afterSquare.pool⟩,
    ⟨cube.pc, afterCube.stack, afterCube.output, afterCube.pool⟩⟩
  · exact add.parity.trans (cube.parity.trans (square.parity.trans (encode.parity.trans c.entry_tag)))
  · rw [show FieldSlot.x.contents s (computedRadicand s) = _ from keep_x c add rfl,
      show FieldSlot.x.contents s (cubedX s) = _ from keep_x c cube rfl, xAfterSquare]
  · have result := add.value
    change ((FieldSlot.work 240).contents s (computedRadicand s)).value =
      (((FieldSlot.work 240).contents s (cubedX s)).value +
        ((FieldSlot.image 0x1198).contents s (cubedX s)).value) % prime at result
    rw [result, cubeMont, seven]
    simpa only [encode_mul, montgomery_seven] using rhs_encoded x

end Discv5.Imported.Secp256k1LiftX.RISCV64
