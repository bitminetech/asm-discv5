import ImportedProofs.Secp256k1Verify.ARM64.AddReplay
import ImportedProofs.Secp256k1Verify.ARM64.AffineAdmission
import ImportedProofs.Secp256k1Verify.ARM64.PointProducts

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.ARM64 (pointAt ValueAt)
open Secp256k1PointDouble (FieldElement)
open Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

def expectedPoint (s : State) (p : ProjectivePoint) :=
  verificationPoint (some ((p.x : FieldElement), (p.y : FieldElement)))
    (((inputHash s : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse (inputS s)).val)
    (((inputR s : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse (inputS s)).val)

def expectedCheck (s : State) (p : ProjectivePoint) := checkPoint (inputR s) (expectedPoint s p)

structure SumStage (s t : State) (p : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0x288#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  output : t.readReg64 .x22 = s.readReg64 .x3
  table : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  frame : BodyFrame s t
  rValue : localScalar t .signatureR = inputR s
  point : affine (pointAt t.mem (t.sp + 384#64)) = expectedPoint s p
  reduced : Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + 384#64)

theorem Entry.pointSum {s t : State} {events : List InstructionObservation}
    {p : ProjectivePoint} (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (products : ProductsReturned s t p) (key : liftX (inputTag s) (inputX s) = some p)
    (curve : CurveConstants s) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧
      tail.length = 4 + Secp256k1PointAdd.ARM64.instructionCount ∧ SumStage s out p ∧ SumTrace s.pc t tail := by
  have small (i : Secp256k1PointAdd.ARM64.Input) :
      Secp256k1PointMul.ARM64.Reduced t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i)) := by
    cases i
    · exact products.reducedG
    · exact products.reducedQ
  have point (i : Secp256k1PointAdd.ARM64.Input) :
      Secp256k1PointDouble.Valid (pointAt t.mem (t.sp + BitVec.ofNat 64 (sumInputOffset i))) := by
    cases i
    · exact products.validG.1
    · exact products.validQ.1
  have call := h.sumAdmission run products.pc products.stack products.live products.frame curve small point
  obtain ⟨tail, out, path, cost, sum, traced⟩ := sum_replay products.pc products.live (run.keeps_code (h.code .verify)) call
  have work := Entry.pointWorkSlice products.stack 544 (by decide)
  have outputR : (⟨t.sp + 384#64, 96⟩ : Region) = localSlot s 384 96 := by
    change (⟨t.sp + BitVec.ofNat 64 384, 96⟩ : Region) = _
    rw [← local_slot_base products.stack 384 96]
    rfl
  have frame : PointFrame s t out 384 544 384 96 :=
    ⟨by decide, by decide, fun p stackAway dstAway => sum.memory p
      (fun hit => stackAway (work ▸ hit)) (fun hit => dstAway (outputR ▸ hit))⟩
  have keep := h.slotKeeps products.stack sum.stack 544 (by decide)
    (h.pointFrameKeeps frame 544 32 (by decide) (by decide))
  refine ⟨tail, out, run.append path, cost, ⟨sum.pc, sum.stack.trans products.stack, sum.live,
    sum.output.trans products.output, sum.table.trans products.table, h.afterPoint products.frame frame,
    (congrArg Crypto.P256.ModAdd.Words.value keep).trans products.sigR, ?_, ?_⟩, traced⟩
  · rw [sum.stack]
    have result := child_sum products.validG products.validQ sum.result
    rw [(lift_valid key).2] at result
    exact result
  · rw [sum.stack]
    exact sum.reduced

structure AffineStage (s t : State) (p : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0x294#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  output : t.readReg64 .x22 = s.readReg64 .x3
  orderRecord : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  frame : BodyFrame s t
  compare : decide ((readLimbs t.mem (t.sp + 480#64)).value % order =
    (readLimbs t.mem (t.sp + 544#64)).value) = expectedCheck s p

theorem Entry.pointNormalize {s t : State} {events : List InstructionObservation}
    {p : ProjectivePoint} (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (sum : SumStage s t p)
    (rPositive : 0 < inputR s) (curve : CurveConstants s) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧
      tail.length ≤ 116673 ∧ AffineStage s out p ∧ NormalizeTrace t tail := by
  have call := h.affineAdmission run sum.pc sum.stack sum.live sum.frame curve sum.reduced
  obtain ⟨tail, out, path, cost, outPC, outSP, outLive, outPointer, outOrder, result, kept, traced⟩ :=
    normalize_point sum.pc sum.live (run.keeps_code (h.code .verify)) call
  have regs := Site.normalize.operands s.pc t sum.pc
  let u := Site.normalize.enter t
  have work : Secp256k1PointAffine.ARM64.callStack u = regionSlice (stack s) 608 320 := by
    change stackRegion u.sp 320 = _
    rw [regs.stack]
    exact Entry.pointWorkSlice sum.stack 320 (by decide)
  have outputR : Secp256k1PointAffine.ARM64.callOutput u = localSlot s 480 64 := by
    unfold Secp256k1PointAffine.ARM64.callOutput
    rw [regs.destination]
    change (⟨t.sp + BitVec.ofNat 64 480, 64⟩ : Region) = _
    rw [← local_slot_base sum.stack 480 64]
    rfl
  have frame : PointFrame s t out 608 320 480 64 :=
    ⟨by decide, by decide, fun p hs ho => kept p (fun hit => by
      rcases hit with frame | output
      · exact hs (work ▸ frame)
      · exact ho (outputR ▸ output))⟩
  have oldR := h.slotKeeps sum.stack outSP 544 (by decide)
    (h.pointFrameKeeps frame 544 32 (by decide) (by decide))
  have valueR : (readLimbs out.mem (out.sp + 544#64)).value = inputR s :=
    (congrArg Crypto.P256.ModAdd.Words.value oldR).trans sum.rValue
  have x := congrArg Prod.fst result
  change (readLimbs out.mem (u.readReg64 .x0)).value =
    (Secp256k1PointAffine.affine (ValueAt u.mem (u.readReg64 .x1))
      (ValueAt u.mem (u.readReg64 .x1 + 32#64)) (ValueAt u.mem (u.readReg64 .x1 + 64#64))).1 at x
  rw [regs.destination, regs.first, regs.memory] at x
  refine ⟨tail, out, run.append path, cost, ⟨outPC, outSP.trans sum.stack, outLive,
    outPointer.trans sum.output, outOrder.trans sum.table, h.afterPoint sum.frame frame, ?_⟩, traced⟩
  change (readLimbs out.mem (t.sp + 480#64)).value =
    (Secp256k1PointAffine.affine (ValueAt t.mem (t.sp + 384#64))
      (ValueAt t.mem (t.sp + 384#64 + 32#64)) (ValueAt t.mem (t.sp + 384#64 + 64#64))).1 at x
  rw [valueR, outSP, x, child_check _ _ _ _ rPositive]
  exact congrArg (checkPoint (inputR s)) sum.point

end Discv5.Imported.Secp256k1Verify.ARM64
