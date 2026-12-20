import ImportedProofs.Secp256k1Sign.RecordSealARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode return_code restoreState restoreRegs savedRegister restored_register)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)


set_option maxRecDepth 38000

def popped (s : State) : State := (s.writeReg64 .sp (s.sp + 2112)).advancePC

theorem pop_effect (s : State) : runDecoded [address .sp .sp 2112] s = popped s := by
  simp [address, popped, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, addWithCarry64_add]
  rfl

structure ExitAccess (s : State) : Prop where
  aligned : (s.sp + 2112#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 2112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : State) : Prop where
  stack : t.sp = s.sp + 2208
  pc : t.pc = s.mem.read64 (s.sp + 2120)
  status : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 2112 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxHeartbeats 2000000 in
theorem exit_effect (s : State) (access : ExitAccess s) : Exited s (runDecoded leave s) := by
  rw [leave, run_append, pop_effect, return_code (popped s) 96 (beq_iff_eq.mpr access.aligned) access.readable]
  refine ⟨?_, ?_, ?_, fun i => restored_register (popped s) 96 i, rfl, rfl⟩
  · change s.sp + 2112#64 + 96#64 = s.sp + 2208#64
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 2112#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (restoreState (popped s) 96).readReg64 .x0 = (popped s).readReg64 .x0
    simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]


end Discv5.RecordBuild.ARM64
