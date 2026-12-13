import ImportedProofs.Secp256k1LiftX.ARM64.LocalReplay
import Proofs.HMACSHA256.ARM64Return

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreRegs restoreState return_code restored_register savedRegister)
open Crypto.ChaCha20.ARM64 (execute)

def pop : Arm64.Instr := .addSubImm .W64 .ADD .sp .sp 192 false

theorem leave_code : Block.leave.ops = [pop] ++ restoreCode 96 := by decide +kernel

theorem pop_effect (s : Arm64.State) :
    execute pop s = {s with sp := s.sp + 192#64, pc := s.pc + 4#64} := by
  simp [pop, execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    addWithCarry64_add]

structure ExitAccess (s : Arm64.State) : Prop where
  aligned : (s.sp + 192#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : Arm64.State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp + 288#64
  status : t.status = s.status
  pc : t.pc = s.mem.read64 (s.sp + 200#64)
  statusCode : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 192#64 + BitVec.ofNat 64 (8 * i.val))

theorem exit_effect (s : Arm64.State) (access : ExitAccess s) :
    Exited s (runDecoded Block.leave.ops s) := by
  let popped := execute pop s
  have memory : popped.mem = s.mem := by unfold popped; rw [pop_effect]
  have sp : popped.sp = s.sp + 192#64 := by unfold popped; rw [pop_effect]
  have status : popped.status = s.status := by unfold popped; rw [pop_effect]
  have aligned : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [sp, access.aligned]
    rfl
  have readable (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [memory, sp]
    exact access.readable i
  rw [leave_code, run_append]
  change Exited s (runDecoded (restoreCode 96#64) popped)
  rw [return_code _ _ aligned readable]
  constructor
  · exact memory
  · change popped.sp + 96#64 = _
    rw [sp, BitVec.add_assoc]
    rfl
  · exact status
  · change popped.mem.read64 (popped.sp + 8#64) = _
    rw [memory, sp, BitVec.add_assoc]
    rfl
  · have unchanged : (restoreState popped 96#64).readReg64 .x0 = popped.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]
    rw [unchanged]
    unfold popped
    rw [pop_effect]
    rfl
  · intro i
    rw [restored_register popped 96#64 i, memory, sp]

end Discv5.Imported.Secp256k1LiftX.ARM64
