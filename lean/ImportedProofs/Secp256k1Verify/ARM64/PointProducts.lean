import ImportedProofs.Secp256k1Verify.ARM64.PointFrame
import ImportedProofs.Secp256k1Verify.ARM64.MulReplay

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Secp256k1PointDouble (Valid Point FieldElement)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.ARM64 (pointAt ValueAt)
open Secp256k1PointMul (Accumulates)
open Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

theorem Entry.pointWorkSlice {s t : State} (sp : t.sp = s.sp - 928#64)
    (size : Nat) (fits : size ≤ 928) :
    stackRegion t.sp size = regionSlice (stack s) (928 - size) size := by
  rw [sp]
  change (⟨s.sp - 928#64 - BitVec.ofNat 64 size, size⟩ : Region) =
    ⟨s.sp - 1856#64 + BitVec.ofNat 64 (928 - size), size⟩
  congr 1
  have index : BitVec.ofNat 64 (928 - size) + BitVec.ofNat 64 size = 928#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  bv_omega

theorem Entry.productFrame {s t u : State} (sp : t.sp = s.sp - 928#64)
    (product : Product) (done : ProductReturn product.site s.pc t u) :
    PointFrame s t u 0 928 product.site.destination 96 := by
  have work := Entry.pointWorkSlice sp 928 (by decide)
  refine ⟨by decide, product.outputFits, ?_⟩
  intro p awayWork awayOutput
  have output : (⟨t.sp + BitVec.ofNat 64 product.site.destination, 96⟩ : Region) =
      localSlot s product.site.destination 96 := by
    rw [← local_slot_base sp product.site.destination 96]
    rfl
  exact done.memory p (fun hit => awayWork (work ▸ hit)) (fun hit => awayOutput (output ▸ hit))

structure ProductsReturned (s out : State) (p : ProjectivePoint) : Prop where
  stack : out.sp = s.sp - 928#64
  pc : out.pc = s.pc + 0x278#64
  live : out.status = .Running
  output : out.readReg64 .x22 = s.readReg64 .x3
  table : out.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  frame : BodyFrame s out
  sigR : localScalar out .signatureR = inputR s
  validG : Accumulates generatorProjective
    (((inputHash s : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse (inputS s)).val)
    (pointAt out.mem (out.sp + 192#64))
  validQ : Accumulates
    (Secp256k1PointDouble.montgomeryPoint (Secp256k1LiftX.montgomeryPoint p).x
      (Secp256k1LiftX.montgomeryPoint p).y (Secp256k1LiftX.montgomeryPoint p).z)
    (((inputR s : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse (inputS s)).val)
    (pointAt out.mem (out.sp + 288#64))
  reducedG : Secp256k1PointMul.ARM64.Reduced out.mem (out.sp + 192#64)
  reducedQ : Secp256k1PointMul.ARM64.Reduced out.mem (out.sp + 288#64)

def ProductsTrace (base : Word) (start : State) (events : List InstructionObservation) : Prop :=
  ∃ mid first second, ProductTrace base .generator start first ∧
    ProductTrace base .publicKey mid second ∧ mid.pc = base + 0x268#64 ∧
    mid.sp = start.sp ∧ mid.status = .Running ∧ events = first ++ second

theorem Entry.pointProducts {s ready t : State} {events : List InstructionObservation}
    {p : ProjectivePoint} (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (prepared : Prepared s ready p) (computed : ComputedScalars s ready t (inputR s) (inputS s) (inputHash s))
    (key : liftX (inputTag s) (inputX s) = some p) (curve : CurveConstants s) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧
      tail.length = 2 * (4 + Secp256k1PointMul.ARM64.instructionCount) ∧ ProductsReturned s out p ∧ ProductsTrace s.pc t tail := by
  obtain ⟨generator, gReduced, q, qValue, qImage, qReduced⟩ := h.pointGenerators prepared computed curve
  have gValid : Valid (pointAt t.mem (t.sp + 96#64)) := by rw [generator]; exact generator_valid
  have first := h.mulPointAdmission run .generator computed.pc computed.stack computed.live computed.frame
    curve gReduced gValid
  obtain ⟨ta, a, ra, ca, aa, traceA⟩ := Product.generator.replay computed.pc computed.live
    (run.keeps_code (h.code .verify)) first
  have runA := run.append ra
  have stackA := aa.stack.trans computed.stack
  have frameG := Entry.productFrame computed.stack .generator aa
  have bodyA := h.afterPoint computed.frame frameG
  have keyG := h.pointSlotKeeps computed.stack aa.stack 0 (by decide)
    (h.pointFrameKeeps frameG 0 96 (by decide) (by decide))
  have qA : pointAt a.mem (a.sp + 0#64) = q := by
    refine keyG.1.trans ?_
    simpa only [BitVec.add_zero] using qValue
  have qLive : Valid (pointAt a.mem (a.sp + 0#64)) := by
    rw [qA, qImage]
    exact (lift_valid key).1
  have qSmall : Secp256k1PointMul.ARM64.Reduced a.mem (a.sp + 0#64) :=
    keyG.2 (by simpa only [BitVec.add_zero] using qReduced)
  have second := h.mulPointAdmission runA .publicKey aa.pc stackA aa.live bodyA curve qSmall qLive
  obtain ⟨tb, out, rb, cb, bb, traceB⟩ := Product.publicKey.replay aa.pc aa.live
    (runA.keeps_code (h.code .verify)) second
  have frameQ := Entry.productFrame stackA .publicKey bb
  have bodyB := h.afterPoint bodyA frameQ
  have stackB := bb.stack.trans stackA
  have savedG := h.pointSlotKeeps stackA bb.stack 192 (by decide)
    (h.pointFrameKeeps frameQ 192 96 (by decide) (by decide))
  have keepR1 := h.slotKeeps computed.stack aa.stack 544 (by decide)
    (h.pointFrameKeeps frameG 544 32 (by decide) (by decide))
  have keepR2 := h.slotKeeps stackA bb.stack 544 (by decide)
    (h.pointFrameKeeps frameQ 544 32 (by decide) (by decide))
  have keepU2 := h.slotKeeps computed.stack aa.stack 704 (by decide)
    (h.pointFrameKeeps frameG 704 32 (by decide) (by decide))
  have u2 : localScalar a .scalarQ = (((inputR s : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse (inputS s)).val) :=
    (congrArg Crypto.P256.ModAdd.Words.value keepU2).trans computed.scalarQ
  refine ⟨ta ++ tb, out, ?_, ?_, ⟨stackB, bb.pc, bb.live, bb.output.trans (aa.output.trans computed.destination),
    bb.table.trans (aa.table.trans computed.modulus), bodyB, (congrArg Crypto.P256.ModAdd.Words.value keepR2).trans
      ((congrArg Crypto.P256.ModAdd.Words.value keepR1).trans computed.signature), ?_, ?_, ?_, ?_⟩,
    ⟨a, ta, tb, traceA, traceB, aa.pc, aa.stack, aa.live, rfl⟩⟩
  · exact run.append (ra.append rb)
  · rw [List.length_append, ca, cb, Nat.two_mul]
  · rw [savedG.1, aa.stack]
    refine ⟨aa.valid, ?_⟩
    have result : affine (pointAt a.mem (t.sp + 192#64)) =
        Secp256k1PointMul.scalarMul (affine (pointAt t.mem (t.sp + 96#64))) (localScalar t .scalarG) := aa.result
    rw [result, generator, computed.scalarG]
  · rw [bb.stack]
    refine ⟨bb.valid, ?_⟩
    have result : affine (pointAt out.mem (a.sp + 288#64)) =
      Secp256k1PointMul.scalarMul (affine (pointAt a.mem (a.sp + 0#64))) (localScalar a .scalarQ) := bb.result
    rw [result, qA, qImage, u2]
  · exact savedG.2 (by rw [aa.stack]; exact aa.reduced)
  · rw [bb.stack]
    exact bb.reduced

end Discv5.Imported.Secp256k1Verify.ARM64
