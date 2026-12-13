import ImportedProofs.Secp256k1LiftX.ARM64.Entry
import Proofs.P256PointLoad.ARMEntry

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.PointLoad.ARM64
  (coordinateAddress loadCoordinate readModulus compareModulus CoordinateGrants
    read_coordinate modulusGrants modulus_effect compare_accept reject_if_carry modulusWordsAt
    ReadCoordinate ModulusReads Comparison)
open Crypto.Kzg.FrFromDigest (digestWords)

def coordinateTest : List Instr :=
  [coordinateAddress 1] ++ loadCoordinate ++ readModulus ++ compareModulus ++ [.bCond .CS 0x148]

theorem coordinate_code : Block.coordinate.ops = coordinateTest := by decide +kernel

def coordinatePointer (s : State) := runDecoded [coordinateAddress 1] s

theorem coordinate_pointer (s : State) :
    (coordinatePointer s).readReg64 .x15 = s.readReg64 .x20 + 1#64 ∧
    (coordinatePointer s).mem = s.mem ∧
    (coordinatePointer s).pc = s.pc + 4#64 ∧
    (coordinatePointer s).status = s.status := by
  simp (config := {decide := true}) [coordinatePointer, coordinateAddress, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.Reg.x15, Arm64.Reg.x20, addWithCarry64_add]

theorem coordinate_pointer_frame (s : State) :
    (coordinatePointer s).sp = s.sp ∧
    (coordinatePointer s).readReg64 .x0 = s.readReg64 .x0 ∧
    (coordinatePointer s).readReg64 .x19 = s.readReg64 .x19 ∧
    (coordinatePointer s).readReg64 .x20 = s.readReg64 .x20 ∧
    (coordinatePointer s).readReg64 .x21 = s.readReg64 .x21 ∧
    (coordinatePointer s).readReg64 .x28 = s.readReg64 .x28 := by
  simp (config := {decide := true}) [coordinatePointer, coordinateAddress, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.Reg.x15, Arm64.Reg.x20, addWithCarry64_add]

def coordinateRead (s : State) := runDecoded loadCoordinate (coordinatePointer s)

def modulusRead (s : State) := runDecoded readModulus (coordinateRead s)

structure CoordinateDecision (s t : State) : Prop where
  pc : t.pc = s.pc +
    if (digestWords s.mem (s.readReg64 .x20 + 1#64)).value < (modulusWordsAt (coordinateRead s)).value
    then 56#64 else 380#64
  coordinate :
    Crypto.P256.PointLoad.ARM64.limbs t = digestWords s.mem (s.readReg64 .x20 + 1#64)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  statusCode : t.readReg64 .x0 = s.readReg64 .x0

private theorem reg_eq {s t : State} (same : s.regs = t.regs) (i : BitVec 5) :
    s.readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
  simp only [Arm64.State.readReg64, same]

private theorem limbs_eq {s t : State} (same : s.regs = t.regs) :
    Crypto.P256.PointLoad.ARM64.limbs s = Crypto.P256.PointLoad.ARM64.limbs t := by
  unfold Crypto.P256.PointLoad.ARM64.limbs
  simp only [Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, reg_eq same]

private theorem limbs_set_pc (s : State) (pc : Word) :
    Crypto.P256.PointLoad.ARM64.limbs (s.setPC pc) = Crypto.P256.PointLoad.ARM64.limbs s := by
  simp only [Crypto.P256.PointLoad.ARM64.limbs, reg_set_pc]

private theorem set_pc_frame (s : State) (pc : Word) :
    (s.setPC pc).sp = s.sp ∧ (s.setPC pc).mem = s.mem ∧ (s.setPC pc).status = s.status :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem coordinate_decision (s : State) (coordinate : CoordinateGrants (coordinatePointer s))
    (modulus : modulusGrants (coordinateRead s)) :
    CoordinateDecision s (runDecoded Block.coordinate.ops s) := by
  rw [coordinate_code, coordinateTest]
  have sub : runDecoded
      ([coordinateAddress 1] ++ loadCoordinate ++ readModulus ++ compareModulus ++ [.bCond .CS 0x148]) s =
      runDecoded [.bCond .CS 0x148] (runDecoded compareModulus (modulusRead s)) := by
    simp only [run_append, modulusRead, coordinateRead, coordinatePointer]
  rw [sub, reject_if_carry]
  have pointer := coordinate_pointer s
  have frame := coordinate_pointer_frame s
  have read : ReadCoordinate (coordinatePointer s) (coordinateRead s) := read_coordinate _ coordinate
  have loaded : ModulusReads (coordinateRead s) (modulusRead s) := modulus_effect _ modulus
  have compared : Comparison (modulusRead s) (runDecoded compareModulus (modulusRead s)) :=
    Crypto.P256.PointLoad.ARM64.compare_effect (modulusRead s)
  have coordinateValue :
      Crypto.P256.PointLoad.ARM64.limbs (modulusRead s) =
        digestWords s.mem (s.readReg64 .x20 + 1#64) := by
    rw [loaded.coordinate, read.words, pointer.2.1, pointer.1]
  have comparedValue : ((runDecoded compareModulus (modulusRead s)).pstate.c = false) ↔
      (digestWords s.mem (s.readReg64 .x20 + 1#64)).value < (modulusWordsAt (coordinateRead s)).value := by
    rw [compare_accept, coordinateValue, loaded.values]
  have pc : (runDecoded compareModulus (modulusRead s)).pc = s.pc + 52#64 := by
    rw [compared.pc, loaded.pc, read.pc, pointer.2.2.1]
    simp only [BitVec.add_assoc]
    rfl
  constructor
  · change _ + _ = _
    rw [pc, BitVec.add_assoc]
    by_cases valid : (digestWords s.mem (s.readReg64 .x20 + 1#64)).value < (modulusWordsAt (coordinateRead s)).value
    · rw [comparedValue.mpr valid, if_pos valid]
      rfl
    · have carry : (runDecoded compareModulus (modulusRead s)).pstate.c = true :=
        Bool.eq_true_of_not_eq_false (fun h => valid (comparedValue.mp h))
      rw [carry, if_neg valid]
      rfl
  · rw [limbs_set_pc]
    exact (limbs_eq compared.registers).trans coordinateValue
  · rw [(set_pc_frame _ _).2.1]
    exact compared.memory.trans (loaded.memory.trans (read.memory.trans pointer.2.1))
  · rw [(set_pc_frame _ _).1]
    exact compared.stack.trans (loaded.stack.trans (read.stack.trans frame.1))
  · rw [(set_pc_frame _ _).2.2]
    exact compared.status.trans (loaded.running.trans (read.status.trans pointer.2.2.2))
  · rw [reg_set_pc]
    exact (reg_eq compared.registers 19).trans (loaded.output.trans (read.output.trans frame.2.2.1))
  · rw [reg_set_pc]
    exact (reg_eq compared.registers 28).trans (loaded.pool.trans (read.pool.trans frame.2.2.2.2.2))
  · rw [reg_set_pc]
    exact (reg_eq compared.registers 0).trans (loaded.code.trans (read.code.trans frame.2.1))

end Discv5.Imported.Secp256k1LiftX.ARM64
