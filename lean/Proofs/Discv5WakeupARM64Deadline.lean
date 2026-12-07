import Proofs.Discv5WakeupARM64
import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5NodeCountARM64Step

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance writeAt)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)
open Discv5.Bucket.ARM64 (Access)

abbrev deadlineReg : Reg := .gpr 20
abbrev temporaryReg : Reg := .gpr 9

def selectEarlier (candidate current : Address) : Address :=
  if candidate < current then candidate else current

theorem eval_select_earlier (base : Address) (s : State)
    (flags : s.pstate = compareFlags (s.readReg64 temporaryReg) (s.readReg64 deadlineReg)) :
    (program base).evalInst (.condSelect .W64 .CSEL deadlineReg temporaryReg deadlineReg .CC) s =
      (s.writeReg64 deadlineReg (selectEarlier (s.readReg64 temporaryReg)
        (s.readReg64 deadlineReg))).advancePC := by
  change (s.writeReg64 deadlineReg
    (if !s.pstate.c then s.readReg64 temporaryReg else s.readReg64 deadlineReg)).advancePC = _
  rw [flags, compare_carry]
  unfold selectEarlier
  change _ = (s.writeReg64 deadlineReg
    (if (s.readReg64 temporaryReg).toNat < (s.readReg64 deadlineReg).toNat
      then s.readReg64 temporaryReg else s.readReg64 deadlineReg)).advancePC
  by_cases smaller : (s.readReg64 temporaryReg).toNat < (s.readReg64 deadlineReg).toNat
  · simp [smaller, show ¬(s.readReg64 deadlineReg).toNat ≤ (s.readReg64 temporaryReg).toNat by omega]
  · simp [smaller, show (s.readReg64 deadlineReg).toNat ≤ (s.readReg64 temporaryReg).toNat by omega]

theorem eval_branch_nonzero (base : Address) (s : State) (off : Address) (a b : Address)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .NE off) s =
      if a = b then s.advancePC else s.setPC (s.pc + off) := by
  change (if !s.pstate.z then s.setPC (s.pc + off) else s.advancePC) = _
  rw [flags, compare_zero]
  by_cases same : a = b <;> simp [same]

theorem eval_decrement (base : Address) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false) s =
      ((s.writeReg64 (.gpr 11) (s.readReg64 (.gpr 11) - 1)).setPState
        (compareFlags (s.readReg64 (.gpr 11)) 1)).advancePC := by
  have sub := Discv5.Action.ARM64.sub_imm base s (.gpr 11) (.gpr 11) 1
  have subValue := congrArg (fun t : State => t.readReg64 (.gpr 11)) sub
  change (AddWithCarry64 (s.readReg64 (.gpr 11)) (~~~1#64) true).1 =
    s.readReg64 (.gpr 11) - 1 at subValue
  change ((s.writeReg64 (.gpr 11)
    (AddWithCarry64 (s.readReg64 (.gpr 11)) (~~~1#64) true).1).setPState
      (compareFlags (s.readReg64 (.gpr 11)) 1)).advancePC = _
  rw [subValue]

end Discv5.Wakeup.ARM64
