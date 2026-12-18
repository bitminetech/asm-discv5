import Proofs.Discv5DeriveKeysARM64Publish

namespace Discv5.DeriveKeys.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode return_code restoreState restoreRegs savedRegister restored_register)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov)

def afterTest (s : State) :=
  ((s.writeReg64 .x9 (s.readReg64 .x0)).writeReg64 .x0 2).setPC (s.pc + 8#64)

theorem test_effect (s : State) : runDecoded testCode s = afterTest s := by
  simp [testCode, afterTest, literal, runDecoded, mov, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, execMoveWide, State.writeReg, State.readReg,
    State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]

def statusRoute (s : State) :=
  (afterTest s).setPC (if s.readReg64 .x0 = 0 then s.pc + 12#64 else s.pc + 244#64)

theorem route_effect (s : State) :
    runDecoded [statusBranch] (afterTest s) = statusRoute s := by
  by_cases h : s.readReg64 .x0 = 0
  · rw [statusRoute, if_pos h]
    simp (config := {decide := true}) [statusBranch, runDecoded, afterTest, execInstWithSvc,
      State.readReg, State.readReg64, State.advancePC, State.setPC, State.writeReg64,
      RegFile.write, RegFile.read, Reg.x9, BitVec.add_assoc] at h ⊢
    simp [h]
  · rw [statusRoute, if_neg h]
    simp (config := {decide := true}) [statusBranch, runDecoded, afterTest, execInstWithSvc,
      State.readReg, State.readReg64, State.advancePC, State.setPC, State.writeReg64,
      RegFile.write, RegFile.read, Reg.x9, BitVec.add_assoc] at h ⊢
    simp [h]

theorem route_trace {base : BitVec 64} {layout : LinkLayout} {s : State}
    (pc : s.pc = base + 0x5c#64) (loaded : (image layout base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    FetchedTrace (program base layout) s
      (Crypto.HMACSHA256.ARM64.decodedEvents testCode s ++
        [instructionObservation statusBranch (afterTest s)]) (statusRoute s) := by
  have test : (runDecoded testCode s).status = .Running := by rw [test_effect]; exact live
  have first := fragment_trace (body_decoded layout).2.1 pc loaded test
  rw [test_effect] at first
  have next : (afterTest s).pc = base + 0x64#64 := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [← route_effect]
  exact first.append (single_trace (body_decoded layout).2.2.1 (by decide) next loaded live
    (.localStep (by decide +kernel)))

def popped (s : State) : State := (s.writeReg64 .sp (s.sp + 752)).advancePC

theorem pop_effect (s : State) : runDecoded [address .sp .sp 752] s = popped s := by
  simp [address, popped, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, addWithCarry64_add]
  rfl

structure ExitAccess (s : State) : Prop where
  aligned : (s.sp + 752#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 752#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : State) : Prop where
  stack : t.sp = s.sp + 848
  pc : t.pc = s.mem.read64 (s.sp + 760)
  status : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 752 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exit_effect (s : State) (access : ExitAccess s) : Exited s (runDecoded leave s) := by
  rw [leave, run_append, pop_effect, return_code _ _ (beq_iff_eq.mpr access.aligned) access.readable]
  refine ⟨?_, ?_, ?_, fun i => restored_register (popped s) 96 i, rfl, rfl⟩
  · change s.sp + 752#64 + 96#64 = s.sp + 848#64
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 752#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (restoreState (popped s) 96).readReg64 .x0 = (popped s).readReg64 .x0
    simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]

end Discv5.DeriveKeys.ARM64
