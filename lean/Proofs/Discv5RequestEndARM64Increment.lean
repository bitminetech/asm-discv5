import Proofs.Discv5RequestEndARM64Purpose

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def raised (v : BitVec 8) : Address := v.zeroExtend 64 + 1

theorem raised_nat (v : BitVec 8) : (raised v).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [raised,BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth]
  change (v.toNat % 2^64 + 1) % 2^64 = _
  omega

theorem raised_byte (v : BitVec 8) :
    (raised v).truncate 8 = BitVec.ofNat 8 (v.toNat+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,raised_nat,BitVec.toNat_ofNat]

def increment (base : Address) (v : BitVec 8) (s : State) :=
  update s 9 (raised v) (sitePC base 27)

private theorem increment_value : ∀ v : BitVec 8,
    ((((AddWithCarry32 ((((v.zeroExtend 64).setWidth 32).setWidth 64).setWidth 32) 1 false).1.zeroExtend 64).truncate 32).zeroExtend 64) =
      raised v := by
  decide +kernel

theorem increment_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) (arg : s.readReg64 (.gpr 9) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s [mark initial.pc 26] (increment initial.pc v s) ∧
      Cursor initial 27 (increment initial.pc v s) := by
  refine cur.reg (j := 27) entry 9 (raised v) ?_ rfl rfl
  change execInstWithSvc noSyscalls (.addSubImm .W32 .ADD (.gpr 9) (.gpr 9) 1 false) s = _
  simp only [execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg32,State.writeReg]
  rw [arg]
  exact congrArg (fun y => (s.writeReg64 (.gpr 9) y).advancePC) (increment_value v)
end Discv5.RequestEnd.ARM64
