import ImportedProofs.Secp256k1LiftX.ARM64.Children
import Proofs.P256ModPow.ARMCode
import Proofs.P256ModPow.WordBits
import Proofs.ModularAdd.ARMMemory

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def readParity : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 96),
   .logicalShift .W64 .EOR .x9 .x9 .x21 .LSL 0]

theorem parity_code : Block.testParity.ops = readParity := by decide +kernel

structure ParityPrepared (s t : State) : Prop where
  parity : t.readReg64 .x9 = s.mem.read64 (s.sp + 96#64) ^^^ s.readReg64 .x21
  pc : t.pc = s.pc + 8#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  output : t.readReg64 .x19 = s.readReg64 .x19
  tag : t.readReg64 .x21 = s.readReg64 .x21
  modulus : t.readReg64 .x28 = s.readReg64 .x28

theorem parity_prepared (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) :
    ParityPrepared s (runDecoded readParity s) := by
  constructor <;> simp (config := {decide := true}) [readParity, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x21,
    aligned, readable, BitVec.add_assoc]

theorem parity_branch (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) :
    (execute parityTest (runDecoded readParity s)).pc = s.pc +
      if (s.mem.read64 (s.sp + 96#64)).getLsbD 0 = (s.readReg64 .x21).getLsbD 0
      then 44#64 else 12#64 := by
  have tested := parity_prepared s aligned readable
  rw [parityTest, Crypto.ARM64.Linked.test_bit_step, tested.parity, BitVec.getLsbD_xor]
  cases a : (s.mem.read64 (s.sp + 96#64)).getLsbD 0 <;>
    cases b : (s.readReg64 .x21).getLsbD 0 <;>
    simp [tested.pc, Arm64.State.advancePC, BitVec.add_assoc]

theorem parity_path {base : Word} {s : State}
    (pc : s.pc = base + 0x15c#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) :
    LinkedExecution (images base) s
      (decodedEvents readParity s ++ [instructionObservation parityTest (runDecoded readParity s)])
      (execute parityTest (runDecoded readParity s)) ∧
    (execute parityTest (runDecoded readParity s)).pc =
      base + (if (s.mem.read64 (s.sp + 96#64)).getLsbD 0 = (s.readReg64 .x21).getLsbD 0
              then 0x188#64 else 0x168#64) := by
  have tested := parity_prepared s aligned readable
  have done := tested.status.trans live
  have ready : (runDecoded readParity s).pc = base + 0x164#64 := by
    rw [tested.pc, pc, BitVec.add_assoc]
    rfl
  have reads := Block.testParity.replay (images base) .lift rfl pc (by exact loaded)
    (parity_code.symm ▸ done)
  rw [parity_code] at reads
  have branch := parity_replay (images base) .lift rfl ready (reads.keeps_code loaded) done
  refine ⟨reads.append branch, ?_⟩
  rw [parity_branch s aligned readable, pc, BitVec.add_assoc]
  split <;> rfl

def afterParity (s : State) := execute parityTest (runDecoded readParity s)

structure ParityState (s : State) : Prop where
  stack : (afterParity s).sp = s.sp
  memory : (afterParity s).mem = s.mem
  status : (afterParity s).status = s.status
  output : (afterParity s).readReg64 .x19 = s.readReg64 .x19
  tag : (afterParity s).readReg64 .x21 = s.readReg64 .x21
  modulus : (afterParity s).readReg64 .x28 = s.readReg64 .x28

theorem parity_state (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) : ParityState s := by
  have view := parity_prepared s aligned readable
  have state : afterParity s =
      ((runDecoded readParity s).setPC (afterParity s).pc) := by
    unfold afterParity
    rw [parityTest, Crypto.ARM64.Linked.test_bit_step]
    split <;> rfl
  constructor
  · rw [state]
    exact view.stack
  · rw [state]
    exact view.memory
  · rw [state]
    exact view.status
  · rw [state, reg_set_pc]
    exact view.output
  · rw [state, reg_set_pc]
    exact view.tag
  · rw [state, reg_set_pc]
    exact view.modulus

theorem parity_value (s : State) :
    ((s.mem.read64 (s.sp + 96#64)).getLsbD 0 = (s.readReg64 .x21).getLsbD 0) ↔
      (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.sp + 96#64)).value % 2 =
        (s.readReg64 .x21).toNat % 2 := by
  have low := Crypto.P256.ModPow.exponent_bit (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.sp + 96#64))
    ⟨0, by decide⟩
  change (s.mem.read64 (s.sp + 96#64)).getLsbD 0 = _ at low
  rw [low, ← BitVec.testBit_toNat, Nat.testBit_zero, Nat.testBit_zero]
  have lhs : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.sp + 96#64)).value % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  have rhs : (s.readReg64 .x21).toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro same
    by_cases v : (s.readReg64 .x21).toNat % 2 = 1
    · simp [v] at same
      omega
    · simp [v] at same
      omega
  · intro same
    simp [same]

end Discv5.Imported.Secp256k1LiftX.ARM64
