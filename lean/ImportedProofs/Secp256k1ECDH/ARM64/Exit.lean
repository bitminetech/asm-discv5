import ImportedProofs.Secp256k1ECDH.ARM64.Validate
import Proofs.ModularAdd.ARMMemory

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode return_code restoreState restored_register
  restoreRegs savedRegister)

def leave : List Arm64.Instr := [address .sp .sp 288] ++ restoreCode 96

theorem leave_checked : Crypto.Poly1305.ARM64.checkStraightLine program 0xec leave = true := by
  decide +kernel

def popped (s : State) : State := (s.writeReg64 .sp (s.sp + 288#64)).advancePC

theorem pop_effect (s : State) : runDecoded [address .sp .sp 288] s = popped s := by
  simp [address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, addWithCarry64_add]
  rfl

structure ExitAccess (s : State) : Prop where
  aligned : (s.sp + 288#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : State) : Prop where
  stack : t.sp = s.sp + 384#64
  pc : t.pc = s.mem.read64 (s.sp + 296#64)
  status : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem exit_effect (s : State) (access : ExitAccess s) : Exited s (runDecoded leave s) := by
  have h : runDecoded leave s = restoreState (popped s) 96 := by
    rw [show leave = [address .sp .sp 288] ++ restoreCode 96 from rfl, run_append, pop_effect]
    have align : (popped s).spAligned = true := beq_iff_eq.mpr access.aligned
    exact return_code _ _ align access.readable
  rw [h]
  refine ⟨?_, ?_, ?_, fun i => restored_register (popped s) 96 i, rfl, rfl⟩
  · change s.sp + 288#64 + 96#64 = s.sp + 384#64
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 288#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (restoreState (popped s) 96).readReg64 .x0 = (popped s).readReg64 .x0
    simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]

theorem exit_step {base : Word} {s : State} (pc : s.pc = base + 0xec#64)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (access : ExitAccess s) :
    LinkedExecution (images base) s (decodedEvents leave s) (runDecoded leave s) :=
  wrapper_fragment leave_checked pc loaded ((exit_effect s access).live.trans live)

end Discv5.Imported.Secp256k1ECDH.ARM64
