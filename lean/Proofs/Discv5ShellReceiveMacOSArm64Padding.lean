import Proofs.Discv5ShellReceiveMacOSArm64Linked
import Proofs.Discv5ActionARM64Scalar
import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive (eventCapacity tailPadding padded_fit)
def rounded (len : Address) : Address := (len + 63#64) &&& (-8#64)

theorem rounded_value (len : Address) (bound : len.toNat ≤ 1280) :
    (rounded len).toNat = 56 + len.toNat + tailPadding len.toNat := by
  have all : ∀ n : Fin 1281, (rounded (BitVec.ofNat 64 n.val)).toNat =
    56 + n.val + tailPadding n.val := by decide +kernel
  simpa only [BitVec.ofNat_toNat] using all ⟨len.toNat, Nat.lt_succ_of_le bound⟩

def paddingInstructions : List Instr :=
  [.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0,
   .bCond .CS 44, .str .B8 .xzr (.PostIndex (.gpr 10) 1), .b (-12)]

theorem padding_image :
    ((Linked.words.drop (820 / 4)).take 4).map decode = paddingInstructions.map some := by
  decide +kernel

def padProgram : Program := Program.ofWords Linked.base Linked.words [] noSyscalls

def comparison (s : State) : State :=
  (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr 10))
    (s.readReg64 (.gpr 11)))).advancePC

theorem padding_comparison (s : State) :
    padProgram.evalInst paddingInstructions[1]! (padProgram.evalInst paddingInstructions[0]! s) =
      (comparison s).setPC (if (s.readReg64 (.gpr 11)).toNat ≤ (s.readReg64 (.gpr 10)).toNat then
        s.pc + 48 else s.pc + 8) := by
  have cmp : padProgram.evalInst paddingInstructions[0]! s = comparison s :=
    Discv5.Action.ARM64.compare_gpr Linked.base s (.gpr 10) (.gpr 11)
  rw [cmp]
  change (if ConditionHolds .CS (Discv5.Model.Closer.ARM64.compareFlags
    (s.readReg64 (.gpr 10)) (s.readReg64 (.gpr 11))) then (comparison s).setPC (s.pc + 4 + 44)
    else (comparison s).setPC (s.pc + 4 + 4)) = _
  change (if (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr 10)) (s.readReg64 (.gpr 11))).c then _ else _) = _
  rw [Discv5.Model.Closer.ARM64.compare_carry]
  by_cases done : (s.readReg64 (.gpr 11)).toNat ≤ (s.readReg64 (.gpr 10)).toNat
  · rw [if_pos (decide_eq_true_eq.mpr done), if_pos done, BitVec.add_assoc]
    rfl
  · rw [if_neg (fun hit => done (decide_eq_true_eq.mp hit)), if_neg done, BitVec.add_assoc]
    rfl

def paddingWrite (s : State) : State :=
  let address := s.readReg64 (.gpr 10)
  ((s.setMem (s.mem.write8 address 0)).writeReg64 (.gpr 10) (address + 1)).advancePC

theorem padding_store_and_back (s : State) (write : s.mem.canWrite (s.readReg64 (.gpr 10)) 1 = true) :
    padProgram.evalInst paddingInstructions[3]! (padProgram.evalInst paddingInstructions[2]! s) =
      (paddingWrite s).setPC (s.pc - 8) := by
  have stored : padProgram.evalInst paddingInstructions[2]! s = paddingWrite s := by
    change (if !(s.mem.canWrite (s.readReg64 (.gpr 10)) 1) then _ else _) = _
    rw [write]
    rfl
  rw [stored]
  change (paddingWrite s).setPC (s.pc + 4 + (-12)) = (paddingWrite s).setPC (s.pc - 8)
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem padding_budget (event len : Address) (fit : len.toNat ≤ 1280)
    (nonWrapping : event.toNat + eventCapacity < 2^64) :
    let start := event + 56 + len
    let stop := event + rounded len
    start.toNat ≤ stop.toNat ∧ stop.toNat - start.toNat = tailPadding len.toNat ∧
      stop.toNat - start.toNat ≤ 7 := by
  have pad := Discv5.ShellReceive.tailPadding_lt len.toNat
  have packet := padded_fit fit
  have start : (event + 56 + len).toNat = event.toNat + 56 + len.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    change ((event.toNat + 56) % 2^64 + len.toNat) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : event.toNat + 56 < 2^64),
      Nat.mod_eq_of_lt (by omega : event.toNat + 56 + len.toNat < 2^64)]
  have stop : (event + rounded len).toNat = event.toNat + 56 + len.toNat + tailPadding len.toNat := by
    rw [BitVec.toNat_add, rounded_value len fit]
    rw [Nat.mod_eq_of_lt (by omega : event.toNat + (56 + len.toNat + tailPadding len.toNat) < 2^64)]
    omega
  dsimp only
  rw [start, stop]
  omega

theorem padding_iteration_decreases (s : State)
    (remaining : (s.readReg64 (.gpr 10)).toNat < (s.readReg64 (.gpr 11)).toNat) :
    (s.readReg64 (.gpr 11)).toNat - ((paddingWrite s).readReg64 (.gpr 10)).toNat + 1 =
      (s.readReg64 (.gpr 11)).toNat - (s.readReg64 (.gpr 10)).toNat := by
  have advance : (paddingWrite s).readReg64 (.gpr 10) = s.readReg64 (.gpr 10) + 1 := by
    simp [paddingWrite, State.advancePC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  rw [advance, BitVec.toNat_add]
  have room := (s.readReg64 (.gpr 11)).isLt
  change (s.readReg64 (.gpr 11)).toNat - (((s.readReg64 (.gpr 10)).toNat + 1) % 2^64) + 1 = _
  rw [Nat.mod_eq_of_lt (by omega : (s.readReg64 (.gpr 10)).toNat + 1 < 2^64)]
  omega

end Discv5.ShellReceive.MacOS.ARM64
