import ImportedProofs.Secp256k1LiftX.ARM64.FirstReturn
import Proofs.P256ModPow.ARMPublicCall

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restore_code_events)

/-- Public placement, call arguments and compressed point data at entry. -/
structure WrapperPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  resultAddress : s.readReg64 .x0 = t.readReg64 .x0
  pointAddress : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr
  tag : originalTag s = originalTag t
  coordinate : originalX s = originalX t

theorem WrapperPublic.outcome {s t : State} (same : WrapperPublic s t) :
    liftX (originalTag s).toNat (originalX s) = liftX (originalTag t).toNat (originalX t) := by
  rw [same.tag, same.coordinate]


/-- The epilogue can load different saved registers in each run. Its trace
    depends only on its entry PC, the stack position and the caller return PC. -/
theorem exit_public {s t : State} (location : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : ExitAccess s) (gt : ExitAccess t)
    (link : (runDecoded Block.leave.ops s).pc = (runDecoded Block.leave.ops t).pc) :
    decodedEvents Block.leave.ops s = decodedEvents Block.leave.ops t := by
  let after (u : State) := execute pop u
  have observation : instructionObservation pop s = instructionObservation pop t :=
    sp_immediate_observation_eq .ADD 192 false s t location stack
  have sp (u : State) : (after u).sp = u.sp + 192#64 := by
    unfold after
    rw [pop_effect]
  have memory (u : State) : (after u).mem = u.mem := by
    unfold after
    rw [pop_effect]
  have pc : (after s).pc = (after t).pc := by
    unfold after
    rw [pop_effect, pop_effect, location]
  have sameSP : (after s).sp = (after t).sp := by rw [sp, sp, stack]
  have ready (u : State) (g : ExitAccess u) :
      (after u).spAligned = true ∧
        ∀ i : Fin 12, (after u).mem.canRead ((after u).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    constructor
    · change ((after u).sp &&& 15#64 == 0#64) = true
      rw [sp, g.aligned]
      rfl
    · intro i
      rw [memory, sp]
      exact g.readable i
  have savedLink : (after s).mem.read64 ((after s).sp + 8#64) =
      (after t).mem.read64 ((after t).sp + 8#64) := by
    rw [memory, memory, sp, sp, BitVec.add_assoc, BitVec.add_assoc]
    exact (exit_effect s gs).pc.symm.trans (link.trans (exit_effect t gt).pc)
  have restore : decodedEvents (restoreCode 96#64) (after s) =
      decodedEvents (restoreCode 96#64) (after t) := by
    rw [restore_code_events _ _ (ready s gs).1 (ready s gs).2,
      restore_code_events _ _ (ready t gt).1 (ready t gt).2, savedLink, pc, sameSP]
  rw [leave_code, decodedEvents_append, decodedEvents_append]
  change [instructionObservation pop s] ++ decodedEvents (restoreCode 96#64) (after s) =
    [instructionObservation pop t] ++ decodedEvents (restoreCode 96#64) (after t)
  exact congrArg₂ List.append (congrArg List.singleton observation) restore

end Discv5.Imported.Secp256k1LiftX.ARM64
