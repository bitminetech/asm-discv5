import ImportedProofs.Secp256k1Sign.WhoBranchARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.Baseline (Address)
open Discv5.IDVerify.ARM64 (run_cons move_effect)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

def pendingTest : List Instr :=
  [mov .x19 .x0,.ldr .W32 .B8 false .x9 (.Offset .x19 124),
   .addSubImm .W32 .SUBS .xzr .x9 1 false,.bCond .NE 500]

theorem pending_decoded (l : LinkLayout) : block l (.test .pending) = pendingTest := rfl

theorem pending_check (s : State) (base : Address) (pc : s.pc = base + 44)
    (access : s.mem.canRead (s.readReg64 .x0 + 124) 1 = true) :
    let t := runDecoded pendingTest s
    t.pc = base + (if s.mem.read8 (s.readReg64 .x0 + 124) = 1#8 then 60 else 556) ∧
      t.readReg64 .x19 = s.readReg64 .x0 ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  have read (u : State) (ok : u.mem.canRead (u.readReg64 .x19 + 124) 1 = true) :
      runDecoded [.ldr .W32 .B8 false .x9 (.Offset .x19 124)] u =
        (u.writeReg64 .x9 ((u.mem.read8 (u.readReg64 .x19 + 124)).zeroExtend 64)).advancePC := by
    simp [runDecoded,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.readSized,State.writeReg,State.writeReg64]
    intro denied
    exact Bool.noConfusion (ok.symm.trans denied)
  let u := (s.writeReg64 .x19 (s.readReg64 .x0)).advancePC
  let b := s.mem.read8 (s.readReg64 .x0 + 124)
  let v := (u.writeReg64 .x9 (b.zeroExtend 64)).advancePC
  have cond : ConditionHolds .NE (AddWithCarry32 (b.zeroExtend 32) (~~~1#32) true).2 =
      decide (b ≠ 1#8) := by
    have test : ∀ x : BitVec 8,
        ConditionHolds .NE (AddWithCarry32 (x.zeroExtend 32) (~~~1#32) true).2 =
        decide (x ≠ 1#8) := by decide +kernel
    exact test b
  let w := v.setPState (AddWithCarry32 (b.zeroExtend 32) (~~~1#32) true).2
  rw [pendingTest,run_cons,move_effect,run_cons,read u access]
  have result : runDecoded [.addSubImm .W32 .SUBS .xzr .x9 1 false,.bCond .NE 500] v =
      if ConditionHolds .NE (AddWithCarry32 (b.zeroExtend 32) (~~~1#32) true).2 then
        w.advancePC.setPC (w.advancePC.pc + 500) else w.advancePC.advancePC := by
    simp [runDecoded,execInstWithSvc,evalAddSub,State.readReg,v,State.readReg32,State.readReg64,State.writeReg64,
      State.advancePC,RegFile.read,RegFile.write,w,AddWithCarry32]
    split <;> rfl
  erw [result,cond]
  by_cases h : b = 1#8
  · rw [if_neg (by simp [h]),if_pos h]
    exact ⟨by change s.pc + 4 + 4 + 4 + 4 = _;rw [pc];bv_omega,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_pos (decide_eq_true h),if_neg h]
    exact ⟨by change s.pc + 4 + 4 + 4 + 500 = _;rw [pc];bv_omega,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnWhoareyou.ARM64
