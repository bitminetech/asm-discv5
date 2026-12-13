import ImportedProofs.Secp256k1LiftX.ARM64.PublicCoordinate
import ImportedProofs.Secp256k1LiftX.ARM64.PublicRadicand

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters PublicFlow operations checkedFlow paired_flow Invocation)

private def storeFlow : LocalStore → PublicFlow
  | .coordinate => [(LocalStore.coordinate.setup[0]!, [15]), (LocalStore.coordinate.setup[1]!, [15]),
      (LocalStore.coordinate.setup[2]!, [])]
  | .one => [(LocalStore.one.setup[0]!, [13]), (LocalStore.one.setup[1]!, [13]),
      (LocalStore.one.setup[2]!, [13]), (LocalStore.one.setup[3]!, [])]
  | .zero => [(LocalStore.zero.setup[0]!, [13]), (LocalStore.zero.setup[1]!, [13]), (LocalStore.zero.setup[2]!, [])]

theorem LocalStore.public_events (store : LocalStore) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (runDecoded store.setup s).status = .Running)
    (liveT : (runDecoded store.setup t).status = .Running) :
    decodedEvents store.setup s = decodedEvents store.setup t := by
  let plan := storeFlow store
  have ops : operations plan = store.setup := by cases store <;> rfl
  have checked : checkedFlow [] plan = true := by cases store <;> decide +kernel
  have noFlags : needsFlags (operations plan) = false := by cases store <;> rfl
  have known : PublicRegisters [] s t :=
    ⟨pc, sp, fun _ hit => (List.not_mem_nil hit).elim⟩
  have events := (paired_flow plan known (fun h => by rw [noFlags] at h; contradiction) checked
    (ops.symm ▸ liveS) (ops.symm ▸ liveT)).1
  rwa [ops] at events

private theorem coordinate_phase {s : State} (entry : LiftEntry s)
    (tag : originalTag s = 2#8 ∨ originalTag s = 3#8) (valid : originalX s < prime) :
    (afterCoordinate s).pc = s.pc + 0x78#64 ∧ (afterCoordinate s).sp = s.sp - 288#64 := by
  obtain ⟨pool, poolValue⟩ := entry.modulusResources.rangeResources entry.entryGeometry
  have head := tag_outcome s entry.entryGeometry.prefix
  have coord := coordinate_decision _ entry.entryGeometry.coordinateGrant pool
  refine ⟨?_, coord.stack.trans head.stack⟩
  have interpreted : s.mem.read8 (s.readReg64 .x1) = 2#8 ∨ s.mem.read8 (s.readReg64 .x1) = 3#8 := tag
  change (runDecoded Block.coordinate.ops (afterTag s)).pc = _
  rw [coord.pc, entry.entryGeometry.coordinateUnchanged, poolValue, head.pc, if_pos interpreted]
  have hv : (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64)).value < prime := valid
  rw [if_pos hv, BitVec.add_assoc]
  rfl

attribute [local irreducible] Invocation.trace

theorem WrapperPublic.checked_events {s t : State} (shared : WrapperPublic s t)
    (aEntry : LiftEntry s) (bEntry : LiftEntry t)
    (tag : originalTag s = 2#8 ∨ originalTag s = 3#8) (valid : originalX s < prime)
    (a : CheckedTrace s) (b : CheckedTrace t) : a.events = b.events := by
  have tagT : originalTag t = 2#8 ∨ originalTag t = 3#8 := shared.tag ▸ tag
  have validT : originalX t < prime := shared.coordinate ▸ valid
  have phaseA := coordinate_phase aEntry tag valid
  have phaseB := coordinate_phase bEntry tagT validT
  have store := LocalStore.coordinate.public_events
    (phaseA.1.trans ((congrArg (· + 0x78#64) shared.pc).trans phaseB.1.symm))
    (phaseA.2.trans ((congrArg (· - 288#64) shared.sp).trans phaseB.2.symm))
    a.opened.status b.opened.status
  have loadedA (routine : Routine) := a.opened.trace.keeps_code (aEntry.code routine)
  have loadedB (routine : Routine) := b.opened.trace.keeps_code (bEntry.code routine)
  have radicand := shared.radicand_events (aEntry.started a.opened) (bEntry.started b.opened)
    a.opened.pc b.opened.pc a.opened.status b.opened.status loadedA loadedB a.radicandStages b.radicandStages
    (a.radicandReturned ▸ a.radicand.live) (b.radicandReturned ▸ b.radicand.live)
  have aPowerPC := a.radicand.pc
  have bPowerPC := b.radicand.pc
  have loc := aPowerPC.trans
    ((congrArg (· + BitVec.ofNat 64 (Call.squareRoot.offset - 16)) shared.pc).trans bPowerPC.symm)
  have powPublic := shared.at_field loc a.radicand.resources.registers b.radicand.resources.registers
  have power :
      Call.squareRoot.headEvents a.rhsState ++ a.power.trace =
        Call.squareRoot.headEvents b.rhsState ++ b.power.trace := by
    exact power_public powPublic aPowerPC a.radicand.live b.radicand.live shared.pc a.power b.power
      a.powerCPU b.powerCPU (a.exponent.trans b.exponent.symm)
  have square := shared.field_events (site := .squareY) (op := .mul) rfl a.powered.fields b.powered.fields
    a.powered.pc b.powered.pc a.powered.live b.powered.live
    (a.powerPath.keeps_code (a.radicandPath.keeps_code (loadedA _)))
    (b.powerPath.keeps_code (b.radicandPath.keeps_code (loadedB _)))
    a.squared.live b.squared.live
  unfold CheckedTrace.events
  rw [shared.tag_events aEntry.entryGeometry.prefix bEntry.entryGeometry.prefix,
    shared.coordinate_events aEntry bEntry, store, radicand, power, square]

end Discv5.Imported.Secp256k1LiftX.ARM64
