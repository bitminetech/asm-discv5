import ImportedProofs.Secp256k1LiftX.ARM64.FieldResources

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModPow (encodeMont)
open Crypto.HMACSHA256 (disjoint_subsets regionSlice_inside)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

structure RadicandReady (initial before after : State) (x : Nat) : Prop where
  resources : FieldResources initial after
  pc : after.pc = initial.pc + BitVec.ofNat 64 (Call.squareRoot.offset - 16)
  live : after.status = .Running
  parity : after.readReg64 .x21 = before.readReg64 .x21
  xMont : (LimbSlot.pointX.contents initial after).value = encodeMont prime x
  radicand : (LimbSlot.radicand.contents initial after).value = encodeMont prime (rhs x)
  frame : ∀ p, ¬ (LimbSlot.pointX.region initial).Contains p →
    ¬ (LimbSlot.radicand.region initial).Contains p → after.mem.cells p = before.mem.cells p

structure RadicandStages (initial before : State) : Prop where
  encoded : FieldSiteEffect initial before (Call.encodeX.fieldReturned .mul before) .encodeX .mul
  squared : FieldSiteEffect initial (Call.encodeX.fieldReturned .mul before)
    (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul before)) .squareX .mul
  cubed : FieldSiteEffect initial (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul before))
    (Call.cubeX.fieldReturned .mul
      (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul before))) .cubeX .mul
  codeEncoded : LinkedExecution (images initial.pc) before (Call.encodeX.fieldEvents .mul before)
    (Call.encodeX.fieldReturned .mul before)
  codeSquared : let before := Call.encodeX.fieldReturned .mul before
    LinkedExecution (images initial.pc) before (Call.squareX.fieldEvents .mul before)
      (Call.squareX.fieldReturned .mul before)
  codeCubed : let before := Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul before)
    LinkedExecution (images initial.pc) before (Call.cubeX.fieldEvents .mul before)
      (Call.cubeX.fieldReturned .mul before)

def radicandEvents (s : State) : List InstructionObservation :=
  let encoded := Call.encodeX.fieldReturned .mul s
  let squared := Call.squareX.fieldReturned .mul encoded
  let cubed := Call.cubeX.fieldReturned .mul squared
  Call.encodeX.fieldEvents .mul s ++ Call.squareX.fieldEvents .mul encoded ++
    Call.cubeX.fieldEvents .mul squared ++ Call.addSeven.fieldEvents .add cubed

private theorem encoded_bound (x : Nat) : encodeMont prime x < prime := Nat.mod_lt _ prime_pos

private theorem radicand_point_separate {initial s : State} (r : FieldResources initial s)
    (out : (frameRegion initial).Disjoint (outputRegion initial)) :
    (LimbSlot.radicand.region initial).Disjoint (LimbSlot.pointX.region initial) :=
  disjoint_subsets out
    (regionSlice_inside _ 192 32 r.frame.toReadable.valid (by change _ ≤ 448; decide))
    (regionSlice_inside _ 0 32 r.output.toReadable.valid (by change _ ≤ 96; decide))

private theorem slot_seven_preserved {initial before after : State} {site : Call} {op : FieldOp}
    (effect : FieldSiteEffect initial before after site op)
    (resources : FieldResources initial before) :
    LimbSlot.montgomerySeven.contents initial after = LimbSlot.montgomerySeven.contents initial before := by
  apply effect.contents_kept
  have within := regionSlice_inside (linkedRegion initial.pc) sevenOffset 32 resources.image.valid
    (by change _ ≤ exponentOffset + 32; decide)
  cases site <;> first
    | exact disjoint_subsets resources.frameImage
        (regionSlice_inside _ _ _ resources.frame.toReadable.valid (by change _ ≤ 448; decide)) within
    | exact disjoint_subsets resources.outputImage
        (regionSlice_inside _ _ _ resources.output.toReadable.valid (by change _ ≤ 96; decide)) within

attribute [local irreducible] Call.fieldReturned Call.fieldEvents

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem radicand_path_exact {initial before : State} (resources : FieldResources initial before)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16))
    (live : before.status = .Running) (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem)
    (separate : (frameRegion initial).Disjoint (outputRegion initial)) (x : Nat) (xBound : x < prime)
    (raw : (LimbSlot.rawX.contents initial before).value = x)
    (r2 : (LimbSlot.montgomeryR2.contents initial before).value = 0x1000007a2000e90a1)
    (seven : (LimbSlot.montgomerySeven.contents initial before).value = 0x700001ab7) :
    ∃ after, LinkedExecution (images initial.pc) before (radicandEvents before) after ∧
      (radicandEvents before).length ≤ 1024 ∧ RadicandReady initial before after x ∧
      RadicandStages initial before ∧
      after = Call.addSeven.fieldReturned .add
        (Call.cubeX.fieldReturned .mul
          (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul before))) := by
  have first : (Call.encodeX.slots.2.1.contents initial before).value < prime := by
    change (LimbSlot.rawX.contents initial before).value < prime
    rwa [raw]
  have second : (Call.encodeX.slots.2.2.contents initial before).value < prime := by
    change (LimbSlot.montgomeryR2.contents initial before).value < prime
    rw [r2]
    decide +kernel
  let encoded := Call.encodeX.fieldReturned .mul before
  obtain ⟨encodePath, encodeCost, encodedSteps⟩ :=
    resources.execute_site_exact .encodeX .mul rfl pc (loaded .lift) (loaded (.arithmetic .mul)) live first second
  have encodedX : (LimbSlot.pointX.contents initial encoded).value = encodeMont prime x :=
    (show _ = multiply (LimbSlot.rawX.contents initial before).value
      (LimbSlot.montgomeryR2.contents initial before).value from encodedSteps.number).trans (by
        rw [raw, r2, encode_input x xBound])
  have xLess : (LimbSlot.pointX.contents initial encoded).value < prime := by
    rw [encodedX]
    exact encoded_bound _
  let squared := Call.squareX.fieldReturned .mul encoded
  obtain ⟨squarePath, squareCost, squareSteps⟩ :=
    encodedSteps.resource.execute_site_exact .squareX .mul rfl encodedSteps.pc
      (encodePath.keeps_code (loaded .lift)) (encodePath.keeps_code (loaded (.arithmetic .mul)))
      encodedSteps.live xLess xLess
  have path2 := encodePath.append squarePath
  have keptX2 := squareSteps.contents_kept .pointX (radicand_point_separate encodedSteps.resource separate)
  have squaredX : (LimbSlot.radicand.contents initial squared).value =
      multiply (encodeMont prime x) (encodeMont prime x) := by
    have eq := squareSteps.number
    change (LimbSlot.radicand.contents initial squared).value = multiply
      (LimbSlot.pointX.contents initial encoded).value (LimbSlot.pointX.contents initial encoded).value at eq
    simpa only [encodedX] using eq
  have sqLess : (LimbSlot.radicand.contents initial squared).value < prime := by
    rw [squaredX, encode_mul]
    exact encoded_bound _
  have xLess2 : (LimbSlot.pointX.contents initial squared).value < prime := by
    rwa [keptX2]
  let cubed := Call.cubeX.fieldReturned .mul squared
  obtain ⟨cubePath, cubeCost, cubeSteps⟩ :=
    squareSteps.resource.execute_site_exact .cubeX .mul rfl squareSteps.pc
      (path2.keeps_code (loaded .lift)) (path2.keeps_code (loaded (.arithmetic .mul)))
      squareSteps.live sqLess xLess2
  have path3 := path2.append cubePath
  have keptX3 := cubeSteps.contents_kept .pointX (radicand_point_separate squareSteps.resource separate)
  have cubedX : (LimbSlot.radicand.contents initial cubed).value =
      multiply (multiply (encodeMont prime x) (encodeMont prime x)) (encodeMont prime x) := by
    have eq := cubeSteps.number
    change (LimbSlot.radicand.contents initial cubed).value = multiply
      (LimbSlot.radicand.contents initial squared).value (LimbSlot.pointX.contents initial squared).value at eq
    rw [squaredX, keptX2, encodedX] at eq
    exact eq
  have cubeLess : (LimbSlot.radicand.contents initial cubed).value < prime := by
    rw [cubedX, encode_mul, encode_mul]
    exact encoded_bound _
  have sevenValue : (LimbSlot.montgomerySeven.contents initial cubed).value = 0x700001ab7 := by
    rw [slot_seven_preserved cubeSteps squareSteps.resource, slot_seven_preserved squareSteps encodedSteps.resource,
      slot_seven_preserved encodedSteps resources, seven]
  have sevenLess : (LimbSlot.montgomerySeven.contents initial cubed).value < prime := by
    rw [sevenValue]
    decide +kernel
  let added := Call.addSeven.fieldReturned .add cubed
  obtain ⟨addPath, addCost, addSteps⟩ :=
    cubeSteps.resource.execute_site_exact .addSeven .add rfl cubeSteps.pc
      (path3.keeps_code (loaded .lift)) (path3.keeps_code (loaded (.arithmetic .add)))
      cubeSteps.live cubeLess sevenLess
  have keptX4 := addSteps.contents_kept .pointX (radicand_point_separate cubeSteps.resource separate)
  refine ⟨added, path3.append addPath, ?_, ⟨addSteps.resource, addSteps.pc, addSteps.live,
    addSteps.parity.trans (cubeSteps.parity.trans (squareSteps.parity.trans encodedSteps.parity)), ?_, ?_, ?_⟩,
    ⟨encodedSteps, squareSteps, cubeSteps, encodePath, squarePath, cubePath⟩, rfl⟩
  · simp only [radicandEvents, List.length_append]
    omega
  · rw [keptX4, keptX3, keptX2, encodedX]
  · have eq := addSteps.number
    change (LimbSlot.radicand.contents initial added).value = ((LimbSlot.radicand.contents initial cubed).value +
      (LimbSlot.montgomerySeven.contents initial cubed).value) % prime at eq
    rw [eq, cubedX, sevenValue, rhs_encoded]
  · intro p awayX awayRhs
    exact (addSteps.frame p awayRhs).trans ((cubeSteps.frame p awayRhs).trans
      ((squareSteps.frame p awayRhs).trans (encodedSteps.frame p awayX)))

theorem radicand_path {initial before : State} (resources : FieldResources initial before)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16))
    (live : before.status = .Running) (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem)
    (separate : (frameRegion initial).Disjoint (outputRegion initial)) (x : Nat) (xBound : x < prime)
    (raw : (LimbSlot.rawX.contents initial before).value = x)
    (r2 : (LimbSlot.montgomeryR2.contents initial before).value = 0x1000007a2000e90a1)
    (seven : (LimbSlot.montgomerySeven.contents initial before).value = 0x700001ab7) :
    ∃ events after, LinkedExecution (images initial.pc) before events after ∧
      events.length ≤ 1024 ∧ RadicandReady initial before after x := by
  obtain ⟨after, run, cost, result, _, _⟩ :=
    radicand_path_exact resources pc live loaded separate x xBound raw r2 seven
  exact ⟨radicandEvents before, after, run, cost, result⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
