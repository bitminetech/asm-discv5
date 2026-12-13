import ImportedProofs.Secp256k1LiftX.ARM64.PublicCalls

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.P256.PointLoad.ARM64 (FieldOp)

theorem WrapperPublic.at_field {s t a b : State} (shared : WrapperPublic s t)
    (loc : a.pc = b.pc) (ha : WorkingRegisters s a) (hb : WorkingRegisters t b) :
    CallPublic a b :=
  ⟨loc, ha.stack.trans ((congrArg (· - 288#64) shared.sp).trans hb.stack.symm),
    ha.output.trans (shared.resultAddress.trans hb.output.symm),
    ha.table.trans ((congrArg (· + BitVec.ofNat 64 modulusOffset) shared.pc).trans hb.table.symm)⟩

theorem WrapperPublic.field_events {s t a b : State} {site : Call} {op : FieldOp}
    (shared : WrapperPublic s t) (kind : site.child = fieldChild op)
    (aFields : FieldResources s a) (bFields : FieldResources t b)
    (locA : a.pc = s.pc + BitVec.ofNat 64 (site.offset - 16))
    (locB : b.pc = t.pc + BitVec.ofNat 64 (site.offset - 16))
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (loadedA : (images s.pc (.arithmetic site.child)).CodeLoaded a.mem)
    (loadedB : (images t.pc (.arithmetic site.child)).CodeLoaded b.mem)
    (doneA : (site.fieldReturned op a).status = .Running)
    (doneB : (site.fieldReturned op b).status = .Running) :
    site.fieldEvents op a = site.fieldEvents op b := by
  have p := shared.at_field (locA.trans ((congrArg (· + BitVec.ofNat 64 (site.offset - 16))
    shared.pc).trans locB.symm)) aFields.registers bFields.registers
  have imageB : (images s.pc (.arithmetic site.child)).CodeLoaded b.mem := shared.pc.symm ▸ loadedB
  exact site.public_field op kind p locA liveA liveB loadedA imageB doneA doneB

attribute [local irreducible] Call.fieldReturned Call.fieldEvents

theorem WrapperPublic.radicand_events {s t a b : State} (shared : WrapperPublic s t)
    (aFields : FieldResources s a) (bFields : FieldResources t b)
    (posA : a.pc = s.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16))
    (posB : b.pc = t.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16))
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (loadedA : ∀ r, (images s.pc r).CodeLoaded a.mem)
    (loadedB : ∀ r, (images t.pc r).CodeLoaded b.mem)
    (stagesA : RadicandStages s a) (stagesB : RadicandStages t b)
    (doneA : (Call.addSeven.fieldReturned .add
      (Call.cubeX.fieldReturned .mul (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul a)))).status =
        .Running)
    (doneB : (Call.addSeven.fieldReturned .add
      (Call.cubeX.fieldReturned .mul (Call.squareX.fieldReturned .mul (Call.encodeX.fieldReturned .mul b)))).status =
        .Running) :
    radicandEvents a = radicandEvents b := by
  have encode := shared.field_events (site := .encodeX) (op := .mul) rfl aFields bFields posA posB
    liveA liveB (loadedA _) (loadedB _) stagesA.encoded.live stagesB.encoded.live
  have aEncoded := stagesA.codeEncoded
  have bEncoded := stagesB.codeEncoded
  have square := shared.field_events (site := .squareX) (op := .mul) rfl
    stagesA.encoded.resource stagesB.encoded.resource stagesA.encoded.pc stagesB.encoded.pc
    stagesA.encoded.live stagesB.encoded.live
    (aEncoded.keeps_code (loadedA _)) (bEncoded.keeps_code (loadedB _))
    stagesA.squared.live stagesB.squared.live
  have aSquared := aEncoded.append stagesA.codeSquared
  have bSquared := bEncoded.append stagesB.codeSquared
  have cube := shared.field_events (site := .cubeX) (op := .mul) rfl
    stagesA.squared.resource stagesB.squared.resource stagesA.squared.pc stagesB.squared.pc
    stagesA.squared.live stagesB.squared.live
    (aSquared.keeps_code (loadedA _)) (bSquared.keeps_code (loadedB _))
    stagesA.cubed.live stagesB.cubed.live
  have aCubed := aSquared.append stagesA.codeCubed
  have bCubed := bSquared.append stagesB.codeCubed
  have add := shared.field_events (site := .addSeven) (op := .add) rfl
    stagesA.cubed.resource stagesB.cubed.resource stagesA.cubed.pc stagesB.cubed.pc
    stagesA.cubed.live stagesB.cubed.live
    (aCubed.keeps_code (loadedA _)) (bCubed.keeps_code (loadedB _)) doneA doneB
  rw [radicandEvents, radicandEvents, encode, square, cube, add]

end Discv5.Imported.Secp256k1LiftX.ARM64
