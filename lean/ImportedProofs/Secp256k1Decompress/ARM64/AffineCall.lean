import ImportedProofs.Secp256k1Decompress.ARM64.Dispatch

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (address)

def affineBranch : Arm64.Instr := .bl 0x13f0#64

def affineState (s : State) : State := execute affineBranch (runDecoded prepareAffine s)

structure PreparedAffine (s t : State) : Prop where
  pc : t.pc = s.pc + 0x13f8#64
  lr : t.readReg64 .lr = s.pc + 12#64
  input : t.readReg64 .x1 = s.sp
  output : t.readReg64 .x0 = s.sp + 96#64
  stack : t.sp = s.sp
  destination : t.readReg64 .x20 = s.readReg64 .x20
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
set_option linter.unusedSimpArgs false in
theorem prepare_affine (s : State) : PreparedAffine s (affineState s) := by
  constructor <;>
    simp (config := {decide := true}) [affineState, affineBranch, prepareAffine, execute, address, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x20, BitVec.truncate_eq_setWidth, BitVec.add_assoc, addWithCarry64_add]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem replay_affine_call {base : Word} {s : State} (pc : s.pc = base + 0x38#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s
      (decodedEvents prepareAffine s ++ [instructionObservation affineBranch (runDecoded prepareAffine s)])
      (affineState s) := by
  have preparedPC : (runDecoded prepareAffine s).pc = s.pc + 8#64 := by
    simp [prepareAffine, address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, BitVec.add_assoc]
  have preparedLive : (runDecoded prepareAffine s).status = .Running := live
  have prepared := fragment prepareAffine_checked pc loaded preparedLive
  have atBranch : (runDecoded prepareAffine s).pc = base + BitVec.ofNat 64 affineSite := by
    rw [preparedPC, pc, BitVec.add_assoc]
    rfl
  have checked : Crypto.Poly1305.ARM64.decodeAt image affineSite = some affineBranch := calls_checked.2
  exact prepared.append (one_step (base := base) (s := runDecoded prepareAffine s) (offset := affineSite)
    (.call 0x13f0#64) checked (by decide) atBranch (prepared.keeps_code loaded) preparedLive
    ((prepare_affine s).live.trans live))

end Discv5.Imported.Secp256k1Decompress.ARM64
