import ImportedProofs.Secp256k1LiftX.ARM64.CorrectSign
import ImportedProofs.Secp256k1LiftX.ARM64.PublishPath

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents decodedEvents_length)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.ARM64 (writable_block)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def returnedPoint (initial out : State) : ProjectivePoint :=
  ⟨(LimbSlot.pointX.contents initial out).value, (LimbSlot.pointY.contents initial out).value,
    (LimbSlot.pointZ.contents initial out).value⟩

structure AcceptedLift (initial : State) (point : ProjectivePoint) : Prop where
  execution : ∃ events out, LinkedExecution (images initial.pc) initial events out ∧
    events.length ≤ 120000 ∧ out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧ out.status = .Running ∧
    out.readReg64 .x0 = 0#64 ∧ returnedPoint initial out = montgomeryPoint point ∧
    ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)

structure AcceptedTrace (s : State) where
  bodyTrace : CheckedTrace s
  body : CheckedBody s bodyTrace.output
  matched : matchingSquare bodyTrace.output
  parity : ParityReady s bodyTrace.output (afterParity (decodedParity bodyTrace.output))
  parityStages : ParityStages s bodyTrace.output
  corrected : SignReady s (afterParity (decodedParity bodyTrace.output))
    (signState s (afterParity (decodedParity bodyTrace.output)))
  signStages : SignStages s (afterParity (decodedParity bodyTrace.output))
  final : PublishedReturn s.pc s (signState s (afterParity (decodedParity bodyTrace.output)))

noncomputable def AcceptedTrace.finishing {s : State} (trace : AcceptedTrace s) : State :=
  signState s (afterParity (decodedParity trace.bodyTrace.output))

noncomputable def AcceptedTrace.events {s : State} (trace : AcceptedTrace s) : List InstructionObservation :=
  trace.bodyTrace.events ++ parityEvents trace.bodyTrace.output ++
    signEvents s (afterParity (decodedParity trace.bodyTrace.output)) ++
    (decodedEvents Block.publish.ops trace.finishing ++ decodedEvents Block.leave.ops (afterPublish trace.finishing))

theorem accepted_lift_exact {s : State} (entry : LiftEntry s) (point : ProjectivePoint)
    (accepted : liftX (originalTag s).toNat (originalX s) = some point) :
    ∃ trace : AcceptedTrace s, LinkedExecution (images s.pc) s trace.events (successReturn trace.finishing) ∧
      trace.events.length ≤ 120000 ∧ returnedPoint s (successReturn trace.finishing) = montgomeryPoint point := by
  have shape : ((originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3) ∧ originalX s < prime := by
    by_contra h
    rw [invalid_encoding _ _ h] at accepted
    contradiction
  have residue : rootCandidate (originalX s) ^ 2 % prime = rhs (originalX s) := by
    by_contra h
    rw [rejected_candidate _ _ shape h] at accepted
    contradiction
  have tag : originalTag s = 2#8 ∨ originalTag s = 3#8 := by
    rcases shape.1 with two | three
    · exact .inl (BitVec.eq_of_toNat_eq two)
    · exact .inr (BitVec.eq_of_toNat_eq three)
  obtain ⟨bodyTrace, path, bodyCost, body⟩ := checked_body_exact entry tag shape.2
  let tested := bodyTrace.output
  have matched := body.agrees.mpr residue
  let decided := afterParity (decodedParity tested)
  obtain ⟨parityRun, parityCost, parity, parityStages⟩ :=
    decode_parity_exact entry body matched (fun r => path.keeps_code (entry.code r))
  have toParity := path.append parityRun
  let finishing := signState s decided
  obtain ⟨correctedRun, signCost, corrected, signStages⟩ :=
    correct_sign_exact parity (fun r => toParity.keeps_code (entry.code r))
  have toFinish := toParity.append correctedRun
  have after := parityRun.append correctedRun
  have frameValid := corrected.fields.frame.toReadable.valid
  have noSaved (off : Nat) (fits : off + 32 ≤ 352) (p : Word)
      (inside : (savedRegion s).Contains p) :
      ¬ (Crypto.HMACSHA256.regionSlice (frameRegion s) off 32).Contains p := by
    intro hit
    exact regionSlices_disjoint _ off 32 352 96 frameValid fits
      (by change _ ≤ 448; decide) p ⟨hit, (savedSlice s).symm ▸ inside⟩
  have savedBytes (p : Word) (inside : (savedRegion s).Contains p) : finishing.mem.cells p = tested.mem.cells p :=
    (corrected.kept p (noSaved 320 (by decide) p inside) (noSaved 224 (by decide) p inside)).trans
      (parity.readonly p (noSaved 288 (by decide) p inside) (noSaved 256 (by decide) p inside))
  have saves := body.saves.transport after (corrected.fields.registers.stack.trans body.saves.stack.symm)
    entry.entryGeometry.savedValid savedBytes
  have outputValid := corrected.fields.output.toReadable.valid
  have layout : OutputGeometry s finishing :=
    ⟨corrected.fields.registers.output, outputValid, entry.entryGeometry.savedValid,
      fun p hp => entry.stackPoint p ⟨entry.entryGeometry.savedInside p hp.2, hp.1⟩⟩
  have yAddress : (LimbSlot.candidate.region s).base = valueY finishing := by
    rw [valueY, corrected.fields.registers.stack]
    change s.sp - 448#64 + 224#64 = s.sp - 288#64 + 64#64
    bv_omega
  have zAddress : (LimbSlot.montgomeryOne.region s).base = valueOne finishing := by
    rw [valueOne, corrected.fields.registers.table]
    change s.pc + BitVec.ofNat 64 (modulusOffset + 40) =
      s.pc + BitVec.ofNat 64 modulusOffset + 40#64
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have yread := corrected.fields.readSlot .candidate
  have zread := corrected.fields.readSlot .montgomeryOne
  rw [yAddress] at yread
  rw [zAddress] at zread
  have ywrite : Crypto.P256.ModAdd.ARM64.WriteBlock finishing.mem (resultY finishing) := by
    rw [resultY, layout.address]
    exact writable_block _ _ 32 outputValid corrected.fields.output.writes (by change _ ≤ 96; decide)
  have zwrite : Crypto.P256.ModAdd.ARM64.WriteBlock finishing.mem (resultZ finishing) := by
    rw [resultZ, layout.address]
    exact writable_block _ _ 64 outputValid corrected.fields.output.writes (by change _ ≤ 96; decide)
  have final := publish_suffix corrected.pc (toFinish.keeps_code (entry.code .lift)) corrected.live
    saves layout yread zread ywrite zwrite
  have oneValid : (⟨valueOne finishing, 32⟩ : Region).Valid := by
    rw [← zAddress]
    exact LimbSlot.montgomeryOne.valid corrected.fields
  have oneInside (p : Word) (hit : (LimbSlot.montgomeryOne.region s).Contains p) :
      (linkedRegion s.pc).Contains p :=
    regionSlice_inside _ _ 32 entry.image.valid (by change _ ≤ exponentOffset + 32; decide) p hit
  have independent : (outputRegion s).Disjoint ⟨valueOne finishing, 32⟩ := by
    rw [← zAddress]
    exact fun p hp => entry.pointImage p ⟨hp.1, oneInside p hp.2⟩
  obtain ⟨dataX, dataY, dataZ⟩ := final.coordinates layout oneValid independent
  have unchangedSlot (p : Word) (inside : (LimbSlot.pointX.region s).Contains p) : finishing.mem.cells p = tested.mem.cells p := by
    have outside (off : Nat) (fits : off + 32 ≤ 448) :
        ¬ (Crypto.HMACSHA256.regionSlice (frameRegion s) off 32).Contains p := fun hp =>
      entry.stackPoint p ⟨regionSlice_inside _ off 32 frameValid fits p hp,
        regionSlice_inside _ 0 32 outputValid (by change _ ≤ 96; decide) p inside⟩
    exact (corrected.kept p (outside 320 (by decide)) (outside 224 (by decide))).trans
      (parity.readonly p (outside 288 (by decide)) (outside 256 (by decide)))
  have priorX : (LimbSlot.pointX.contents s finishing).value = encodeMont prime (originalX s) := by
    have kept := read_limbs_on (LimbSlot.pointX.valid corrected.fields) unchangedSlot 0
      (by change 0 + 32 ≤ 32; decide)
    have eq : LimbSlot.pointX.contents s finishing = LimbSlot.pointX.contents s tested := by
      simpa only [LimbSlot.contents, BitVec.add_zero] using kept
    rw [eq, body.xMont]
  have unchangedOne (p : Word) (inside : (LimbSlot.montgomeryOne.region s).Contains p) :
      finishing.mem.cells p = s.mem.cells p := by
    have outOfStack (off : Nat) (fits : off + 32 ≤ 448) :
        ¬ (Crypto.HMACSHA256.regionSlice (frameRegion s) off 32).Contains p := fun hp =>
      entry.stackImage p ⟨regionSlice_inside _ off 32 frameValid fits p hp, oneInside p inside⟩
    exact (corrected.kept p (outOfStack 320 (by decide)) (outOfStack 224 (by decide))).trans
      ((parity.readonly p (outOfStack 288 (by decide)) (outOfStack 256 (by decide))).trans
        (body.imageUnchanged p (oneInside p inside)))
  have priorOne : (readLimbs finishing.mem (valueOne finishing)).value = 0x1000003d1 := by
    have eq := read_limbs_on (LimbSlot.montgomeryOne.valid corrected.fields) unchangedOne 0
      (by change 0 + 32 ≤ 32; decide)
    have same : LimbSlot.montgomeryOne.contents s finishing = LimbSlot.montgomeryOne.contents s s := by
      simpa only [LimbSlot.contents, BitVec.add_zero] using eq
    rw [← zAddress]
    change (LimbSlot.montgomeryOne.contents s finishing).value = _
    rw [same, entry.one, montgomery_one]
  have specification := choose_y (originalTag s).toNat (originalX s) shape ((square_check _).mpr residue)
  rw [accepted] at specification
  have expected : montgomeryPoint point = ⟨encodeMont prime (originalX s), selectedY s, 0x1000003d1⟩ := by
    simpa only [Option.map_some, Option.some.injEq, parity_operand, selectedY] using specification
  let trace : AcceptedTrace s := ⟨bodyTrace, body, matched, parity, parityStages, corrected, signStages, final⟩
  refine ⟨trace, toFinish.append final.execution, ?_, ?_⟩
  · simp only [trace, AcceptedTrace.events, AcceptedTrace.finishing, List.length_append, decodedEvents_length]
    have publish : Block.publish.ops.length ≤ 16 := by decide +kernel
    have leave : Block.leave.ops.length ≤ 16 := by decide +kernel
    omega
  change returnedPoint s (successReturn finishing) = montgomeryPoint point
  rw [expected, returnedPoint]
  have resultX : (LimbSlot.pointX.contents s (successReturn finishing)).value = encodeMont prime (originalX s) := by
    change (readLimbs (successReturn finishing).mem ((outputRegion s).base + 0#64)).value = _
    rw [BitVec.add_zero, dataX]
    change (readLimbs finishing.mem ((outputRegion s).base + 0#64)).value = _ at priorX
    rwa [BitVec.add_zero] at priorX
  have resultY : (LimbSlot.pointY.contents s (successReturn finishing)).value = selectedY s := by
    have outAddress : resultY finishing = (LimbSlot.pointY.region s).base := congrArg (· + 32#64) layout.address
    rw [LimbSlot.contents, ← outAddress, dataY, ← yAddress]
    exact corrected.candidate
  have resultZ : (LimbSlot.pointZ.contents s (successReturn finishing)).value = 0x1000003d1 := by
    have outAddress : resultZ finishing = (LimbSlot.pointZ.region s).base := congrArg (· + 64#64) layout.address
    rw [LimbSlot.contents, ← outAddress, dataZ]
    exact priorOne
  rw [resultX, resultY, resultZ]

theorem accepted_lift {s : State} (entry : LiftEntry s) (point : ProjectivePoint)
    (accepted : liftX (originalTag s).toNat (originalX s) = some point) : AcceptedLift s point := by
  obtain ⟨trace, run, cost, pointValue⟩ := accepted_lift_exact entry point accepted
  exact ⟨⟨trace.events, successReturn trace.finishing, run, cost, trace.final.pc, trace.final.sp,
    trace.final.status, trace.final.resultCode, pointValue, trace.final.registers⟩⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
