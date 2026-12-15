import Proofs.Discv5ShellReceiveMacOSArm64AbsoluteArchive
import Proofs.Discv5ShellReceiveMacOSAbsoluteClock
import Arm64.Trusted.ISA.Semantics

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.Macos.Arm64AbsoluteArchive (words)
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus stepsTo residue threshold
  absolute_carry_means_no_remaining_sample)

def addTick : Instr := .addSubShift .W64 .ADDS (.gpr 24) .x0 (.gpr 12) .LSL 0
def chooseUnarmed : Instr := .bCond .CS 0x1f8

theorem exact_carry_sites : ((words.drop 39).take 2).map decode =
    [some addTick, some chooseUnarmed] := by decide +kernel

theorem unsigned_carry (tick delta : Address) :
    (AddWithCarry64 tick delta false).2.c = decide (modulus ≤ tick.toNat + delta.toNat) := by
  let sum : BitVec 65 := delta.zeroExtend 65 + tick.zeroExtend 65
  have sumNat : sum.toNat = tick.toNat + delta.toNat := by
    have fitTick := tick.isLt
    have fitDelta := delta.isLt
    simp only [sum, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : delta.toNat < 2^65),
      Nat.mod_eq_of_lt (by omega : tick.toNat < 2^65),
      Nat.mod_eq_of_lt (by omega : delta.toNat + tick.toNat < 2^65), Nat.add_comm]
  change (0#65 + sum).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide, sumNat]
  rfl

def carryProgram (base : Address) : Program := Program.ofWords base words [] noSyscalls

def afterAdd (s : State) : State :=
  let result := AddWithCarry64 (s.readReg64 .x0) (s.readReg64 (.gpr 12)) false
  ((s.writeReg64 (.gpr 24) result.1).setPState result.2).advancePC

theorem actual_add (base : Address) (s : State) :
    (carryProgram base).evalInst addTick s = afterAdd s := by
  change ((s.writeReg64 (.gpr 24) (AddWithCarry64 (s.readReg64 .x0)
      ((s.readReg64 (.gpr 12)) <<< 0) false).1).setPState
      (AddWithCarry64 (s.readReg64 .x0) ((s.readReg64 (.gpr 12)) <<< 0) false).2).advancePC = _
  rw [BitVec.shiftLeft_zero]
  rfl

theorem actual_branch (base : Address) (s : State) :
    (carryProgram base).evalInst chooseUnarmed ((carryProgram base).evalInst addTick s) =
      (afterAdd s).setPC
        (if modulus ≤ (s.readReg64 .x0).toNat + (s.readReg64 (.gpr 12)).toNat
        then s.pc + 0x1fc else s.pc + 8) := by
  rw [actual_add]
  change (if (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 (.gpr 12)) false).2.c
     then (afterAdd s).setPC (s.pc + 4 + 0x1f8) else (afterAdd s).advancePC) = _
  rw [unsigned_carry, BitVec.add_assoc]
  split
  · rename_i carry
    rw [if_pos (of_decide_eq_true carry)]
    rfl
  · rename_i carry
    rw [if_neg (fun h => carry (decide_eq_true h))]
    change (afterAdd s).setPC (s.pc + 4 + 4) = _
    rw [BitVec.add_assoc]
    rfl

theorem carry_enters_unarmed_when_epoch_cannot_reach (base : Address) (s : State)
    {numerator denominator deadline : Nat}
    (positive : 0 < numerator)
    (future : residue (s.readReg64 .x0).toNat numerator < threshold deadline denominator)
    (thresholdFits : threshold deadline denominator < modulus)
    (delta : (s.readReg64 (.gpr 12)).toNat =
      stepsTo (threshold deadline denominator - residue (s.readReg64 .x0).toNat numerator) numerator)
    (carry : modulus ≤ (s.readReg64 .x0).toNat + (s.readReg64 (.gpr 12)).toNat) :
    ((carryProgram base).evalInst chooseUnarmed ((carryProgram base).evalInst addTick s)).pc =
      s.pc + 0x1fc ∧
    ∀ sampled, (s.readReg64 .x0).toNat ≤ sampled → sampled < modulus →
      residue sampled numerator < threshold deadline denominator := by
  constructor
  · rw [actual_branch, if_pos carry]
    rfl
  · intro sampled after representable
    exact absolute_carry_means_no_remaining_sample positive future thresholdFits
      (by rwa [delta] at carry) after representable

end Discv5.ShellReceive.MacOS.ARM64
