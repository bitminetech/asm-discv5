import ImportedProofs.Secp256k1LiftX.ARM64.SquarePath
import ImportedProofs.Secp256k1LiftX.ARM64.SavedFrame

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.ARM64 (stack destination Invocation exponentInput)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def originalX (s : State) : Nat :=
  (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64)).value

def originalTag (s : State) : BitVec 8 := s.mem.read8 (s.readReg64 .x1)

structure CheckedBody (initial beforeGate : State) : Prop where
  gate : RootChecked initial.pc beforeGate
  agrees : matchingSquare beforeGate ↔ rootCandidate (originalX initial) ^ 2 % prime = rhs (originalX initial)
  saves : SavedEntry initial beforeGate
  resources : FieldResources initial beforeGate
  tag : beforeGate.readReg64 .x21 = (originalTag initial).setWidth 64
  candidate : (LimbSlot.candidate.contents initial beforeGate).value =
    encodeMont prime (rootCandidate (originalX initial))
  xMont : (LimbSlot.pointX.contents initial beforeGate).value = encodeMont prime (originalX initial)
  imageUnchanged : ∀ p, (linkedRegion initial.pc).Contains p → beforeGate.mem.cells p = initial.mem.cells p
  nonCoordinate : ∀ p, (outputRegion initial).Contains p → ¬ (LimbSlot.pointX.region initial).Contains p →
    beforeGate.mem.cells p = initial.mem.cells p

structure CheckedTrace (s : State) where
  rhsState : State
  powerState : State
  power : Invocation (powAddress s.pc)
  opened : BodyStarted s
  radicand : RadicandReady s (readyToEncode s) rhsState (originalX s)
  radicandStages : RadicandStages s (readyToEncode s)
  radicandReturned : rhsState = Call.addSeven.fieldReturned .add
    (Call.cubeX.fieldReturned .mul
      (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul (readyToEncode s))))
  radicandPath : LinkedExecution (images s.pc) (readyToEncode s) (radicandEvents (readyToEncode s)) rhsState
  powered : CandidateReady s rhsState powerState (originalX s)
  powerCPU : CPUProjection power.cpu = CPUProjection (powerEntry rhsState)
  exponent : exponentInput power.cpu = sqrtExponent
  powerPath : LinkedExecution (images s.pc) rhsState
    (Call.squareRoot.headEvents rhsState ++ power.trace) powerState
  squared : SquareReady s powerState (Call.squareY.fieldReturned .mul powerState) (originalX s)

def CheckedTrace.output {s : State} (trace : CheckedTrace s) : State :=
  Call.squareY.fieldReturned .mul trace.powerState

def CheckedTrace.events {s : State} (trace : CheckedTrace s) : List InstructionObservation :=
  decodedEvents Block.tag.ops s ++ decodedEvents Block.coordinate.ops (afterTag s) ++
    decodedEvents LocalStore.coordinate.setup (afterCoordinate s) ++ radicandEvents (readyToEncode s) ++
    (Call.squareRoot.headEvents trace.rhsState ++ trace.power.trace) ++ Call.squareY.fieldEvents .mul trace.powerState

theorem checked_body_exact {s : State} (entry : LiftEntry s)
    (tag : originalTag s = 2#8 ∨ originalTag s = 3#8) (inRange : originalX s < prime) :
    ∃ trace : CheckedTrace s, LinkedExecution (images s.pc) s trace.events trace.output ∧
      trace.events.length ≤ 117200 ∧ CheckedBody s trace.output := by
  have opened := start_body entry.entryGeometry entry.modulusResources tag inRange
  have ready := entry.started opened
  have held (offset : Nat) (fits : offset + 32 ≤ exponentOffset + 32) :=
    entry.started_constant opened offset fits
  have keptR2 : (LimbSlot.montgomeryR2.contents s (readyToEncode s)).value = 0x1000007a2000e90a1 := by
    change (readLimbs (readyToEncode s).mem (s.pc + BitVec.ofNat 64 (modulusOffset + 72))).value = _
    rw [held (modulusOffset + 72) (by decide)]
    exact entry.r2
  have keptSeven : (LimbSlot.montgomerySeven.contents s (readyToEncode s)).value = 0x700001ab7 := by
    change (readLimbs (readyToEncode s).mem (s.pc + BitVec.ofNat 64 sevenOffset)).value = _
    rw [held sevenOffset (by decide)]
    exact entry.seven
  obtain ⟨rhsState, rhsPath, rhsCost, rhsResult, rhsStages, rhsReturned⟩ :=
    radicand_path_exact ready opened.pc opened.status (fun image => opened.trace.keeps_code (entry.code image))
      entry.stackPoint _ inRange (congrArg Crypto.P256.ModAdd.Words.value (LiftEntry.started_raw opened))
      keptR2 keptSeven
  have prefixPath := opened.trace.append rhsPath
  have geometry := power_geometry rhsResult.pc rhsResult.resources.registers.stack rhsResult.resources.registers.table
  have frameValid := rhsResult.resources.frame.toReadable.valid
  have outputValid := rhsResult.resources.output.toReadable.valid
  have xInside := regionSlice_inside (outputRegion s) 0 32 outputValid (by change _ ≤ 96; decide)
  have rhsInside := regionSlice_inside (frameRegion s) 192 32 frameValid (by change _ ≤ 448; decide)
  have scratchInside := regionSlice_inside (frameRegion s) 256 32 frameValid (by change _ ≤ 448; decide)
  have imageBeforePower (p : Word) (inside : (linkedRegion s.pc).Contains p) :
      rhsState.mem.cells p = s.mem.cells p :=
    (rhsResult.frame p (fun hx => entry.pointImage p ⟨xInside p hx, inside⟩)
      (fun hr => entry.stackImage p ⟨rhsInside p hr, inside⟩)).trans (entry.start_keeps_image opened p inside)
  have one : (LimbSlot.montgomeryOne.contents s rhsState).value = encodeMont prime 1 := by
    have same := read_limbs_on entry.image.valid imageBeforePower (modulusOffset + 40)
      (by change _ ≤ exponentOffset + 32; decide)
    change (readLimbs rhsState.mem (s.pc + BitVec.ofNat 64 (modulusOffset + 40))).value = _
    simp only [linkedRegion] at same
    rw [same]
    exact entry.one
  have exponent : (LimbSlot.exponent.contents s rhsState).value = sqrtExponent := by
    have same := read_limbs_on entry.image.valid imageBeforePower exponentOffset
      (by change _ ≤ exponentOffset + 32; decide)
    change (readLimbs rhsState.mem (s.pc + BitVec.ofNat 64 exponentOffset)).value = _
    simp only [linkedRegion] at same
    rw [same]
    exact entry.exponent
  obtain ⟨power, powerState, powerPath, powerCost, powered, powerCPU, powerExponent⟩ := power_path_exact entry rhsResult
    (fun image => prefixPath.keeps_code (entry.code image)) one exponent
  have pathToSquare := prefixPath.append powerPath
  let squareState := Call.squareY.fieldReturned .mul powerState
  obtain ⟨squarePath, squareCost, square⟩ := square_path_exact powered rhsResult.radicand geometry
    (fun image => pathToSquare.keeps_code (entry.code image))
  have pathToGate := pathToSquare.append squarePath
  obtain ⟨test, agrees⟩ := square.test (pathToGate.keeps_code (entry.code .lift))
  have childStack p (hit : (stack (powerEntry rhsState)).Contains p) : (frameRegion s).Contains p :=
    regionSlice_inside _ 0 160 frameValid (by change _ ≤ 448; decide) p (geometry.work ▸ hit)
  have childOutput p (hit : (destination (powerEntry rhsState)).Contains p) : (frameRegion s).Contains p :=
    regionSlice_inside _ 224 32 frameValid (by change _ ≤ 448; decide) p (geometry.result ▸ hit)
  have unchanged (p : Word) (inside : (linkedRegion s.pc).Contains p) :
      squareState.mem.cells p = s.mem.cells p :=
    (square.frame p (fun hit => entry.stackImage p ⟨scratchInside p hit, inside⟩)).trans
      ((powered.shared p (.inl (.inl inside))
        (fun hit => entry.stackImage p ⟨childStack p hit, inside⟩)
        (fun hit => entry.stackImage p ⟨childOutput p hit, inside⟩)).trans (imageBeforePower p inside))
  have xBytes (p : Word) (inside : (LimbSlot.pointX.region s).Contains p) :
      squareState.mem.cells p = rhsState.mem.cells p :=
    (square.frame p (fun hit => entry.stackPoint p ⟨scratchInside p hit, xInside p inside⟩)).trans
      (powered.shared p (.inr (.inr (xInside p inside)))
        (fun hit => entry.stackPoint p ⟨childStack p hit, xInside p inside⟩)
        (fun hit => entry.stackPoint p ⟨childOutput p hit, xInside p inside⟩))
  have xValue : (LimbSlot.pointX.contents s squareState).value = encodeMont prime (originalX s) := by
    have same := read_limbs_on (LimbSlot.pointX.valid square.resources) xBytes 0
      (by change 0 + 32 ≤ 32; decide)
    have eq : LimbSlot.pointX.contents s squareState = LimbSlot.pointX.contents s rhsState := by
      simpa only [LimbSlot.contents, BitVec.add_zero] using same
    rw [eq, rhsResult.xMont]
  have savedFound (p : Word) (inside : (savedRegion s).Contains p) :
      squareState.mem.cells p = (readyToEncode s).mem.cells p := by
    have onStack := entry.entryGeometry.savedInside p inside
    have slot := (savedSlice s).symm ▸ inside
    have noX (hit : (LimbSlot.pointX.region s).Contains p) : False :=
      entry.stackPoint p ⟨onStack, xInside p hit⟩
    have noR (hit : (LimbSlot.radicand.region s).Contains p) : False :=
      regionSlices_disjoint _ 192 32 352 96 frameValid (by decide) (by change _ ≤ 448; decide)
        p ⟨hit, slot⟩
    have noWork (hit : (stack (powerEntry rhsState)).Contains p) : False :=
      regionSlices_disjoint _ 0 160 352 96 frameValid (by decide) (by change _ ≤ 448; decide)
        p ⟨geometry.work ▸ hit, slot⟩
    have noDest (hit : (destination (powerEntry rhsState)).Contains p) : False :=
      regionSlices_disjoint _ 224 32 352 96 frameValid (by decide) (by change _ ≤ 448; decide)
        p ⟨geometry.result ▸ hit, slot⟩
    have noSquare (hit : (LimbSlot.scratch.region s).Contains p) : False :=
      regionSlices_disjoint _ 256 32 352 96 frameValid (by decide) (by change _ ≤ 448; decide)
        p ⟨hit, slot⟩
    exact (square.frame p noSquare).trans
      ((powered.shared p (.inr (.inl onStack)) noWork noDest).trans (rhsResult.frame p noX noR))
  have saves := (opened_saves entry opened).transport ((rhsPath.append powerPath).append squarePath)
    (square.resources.registers.stack.trans opened.sp.symm) entry.entryGeometry.savedValid savedFound
  have outputFrame (p : Word) (inOutput : (outputRegion s).Contains p)
      (notX : ¬ (LimbSlot.pointX.region s).Contains p) : squareState.mem.cells p = s.mem.cells p := by
    have outsideStack : ¬ (frameRegion s).Contains p := fun hit => entry.stackPoint p ⟨hit, inOutput⟩
    have bySquare := square.frame p (fun h => outsideStack (scratchInside p h))
    have byPower := powered.shared p (.inr (.inr inOutput))
      (fun h => outsideStack (childStack p h)) (fun h => outsideStack (childOutput p h))
    have byRadicand := rhsResult.frame p notX (fun h => outsideStack (rhsInside p h))
    exact bySquare.trans (byPower.trans (byRadicand.trans (entry.start_keeps_outside_frame opened p outsideStack)))
  let trace : CheckedTrace s := ⟨rhsState, powerState, power, opened, rhsResult, rhsStages, rhsReturned,
    rhsPath, powered, powerCPU, powerExponent, powerPath, square⟩
  refine ⟨trace, pathToGate, ?_, ⟨test, agrees, saves, square.resources, ?_, square.candidate,
    xValue, unchanged, outputFrame⟩⟩
  · simp only [trace, CheckedTrace.events, List.length_append, decodedEvents_length]
    simp only [List.length_append] at powerCost
    have a : Block.tag.ops.length ≤ 16 := by decide +kernel
    have b : Block.coordinate.ops.length ≤ 16 := by decide +kernel
    have c : LocalStore.coordinate.setup.length ≤ 4 := by decide +kernel
    omega
  · exact square.parity.trans (powered.parity.trans (rhsResult.parity.trans opened.parity))

theorem checked_body {s : State} (entry : LiftEntry s)
    (tag : originalTag s = 2#8 ∨ originalTag s = 3#8) (inRange : originalX s < prime) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 117200 ∧ CheckedBody s t := by
  obtain ⟨trace, path, cost, checked⟩ := checked_body_exact entry tag inRange
  exact ⟨trace.events, trace.output, path, cost, checked⟩

def wellFormedInput (s : State) : Prop :=
  (originalTag s = 2#8 ∨ originalTag s = 3#8) ∧ originalX s < prime

def rejectionMemory (initial out : State) : Prop :=
  (wellFormedInput initial →
    (LimbSlot.pointX.contents initial out).value = encodeMont prime (originalX initial)) ∧
  ∀ p, (outputRegion initial).Contains p →
    (wellFormedInput initial → ¬ (LimbSlot.pointX.region initial).Contains p) →
    out.mem.read8 p = initial.mem.read8 p

private theorem malformed_leaves_output {s out : State} (entry : LiftEntry s)
    (result : FrameOnlyReturned s out) (malformed : ¬ wellFormedInput s) : rejectionMemory s out := by
  refine ⟨fun h => (malformed h).elim, ?_⟩
  intro p output _
  apply read8_of_cell
  exact result.outsideSave p (caller_outside_delta (savedRegion s) entry.entryGeometry.savedValid p
    (fun saved => entry.stackPoint p ⟨entry.entryGeometry.savedInside p saved, output⟩))

structure RejectedLift (initial : State) : Prop where
  execution : ∃ events out, LinkedExecution (images initial.pc) initial events out ∧
    events.length ≤ 120000 ∧ out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧ out.status = .Running ∧
    out.readReg64 .x0 = 5#64 ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)) ∧
    rejectionMemory initial out

theorem rejected_lift {s : State} (entry : LiftEntry s)
    (invalid : liftX (originalTag s).toNat (originalX s) = none) : RejectedLift s := by
  by_cases tag : originalTag s = 2#8 ∨ originalTag s = 3#8
  · by_cases inRange : originalX s < prime
    · have specTag : (originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3 := by
        rcases tag with two | three
        · exact .inl (congrArg BitVec.toNat two)
        · exact .inr (congrArg BitVec.toNat three)
      have nonsquare : rootCandidate (originalX s) ^ 2 % prime ≠ rhs (originalX s) := by
        intro agrees
        simp only [liftX, if_pos (And.intro specTag inRange), if_pos agrees] at invalid
        contradiction
      obtain ⟨_, before, body, bodyCost, result⟩ := checked_body entry tag inRange
      have rejected : ¬ matchingSquare before := fun accepted => nonsquare (result.agrees.mp accepted)
      have done := nonsquare_suffix result.gate result.saves (body.keeps_code (entry.code .lift)) rejected
      have output : rejectionMemory s (runDecoded Block.leave.ops (afterSquareGate before)) := by
        refine ⟨fun _ => ?_, ?_⟩
        · rw [LimbSlot.contents, done.memory]
          exact result.xMont
        · intro p inside away
          rw [done.memory]
          exact read8_of_cell _ (result.nonCoordinate p inside (away ⟨tag, inRange⟩))
      refine ⟨⟨_, _, body.append done.execution, ?_, done.pc, done.sp, done.status, done.result, done.registers, output⟩⟩
      simp only [List.length_append, decodedEvents_length]
      have check : Block.checkRoot.ops.length ≤ 16 := by decide +kernel
      have leave : Block.leave.ops.length ≤ 16 := by decide +kernel
      omega
    · have done := invalid_range_from_entry entry.entryGeometry entry.modulusResources tag (Nat.le_of_not_gt inRange)
      refine ⟨⟨_, _, done.native, ?_, done.returned.pc, done.returned.stack, done.returned.live,
        done.returned.status, done.returned.nonvolatile,
        malformed_leaves_output entry done.returned (fun h => inRange h.2)⟩⟩
      simp only [List.length_append, decodedEvents_length]
      decide +kernel
  · have bad : rejectedTag s := ⟨fun two => tag (.inl two), fun three => tag (.inr three)⟩
    have done := invalid_tag_replay s entry.entryGeometry.prefix bad
    refine ⟨⟨_, _, done.native, ?_, done.returned.pc, done.returned.stack, done.returned.live,
      done.returned.status, done.returned.nonvolatile,
      malformed_leaves_output entry done.returned (fun h => tag h.1)⟩⟩
    simp only [List.length_append, decodedEvents_length]
    decide +kernel

end Discv5.Imported.Secp256k1LiftX.ARM64
