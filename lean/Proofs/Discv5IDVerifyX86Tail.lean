import Proofs.Discv5IDVerifyX86Replay
import ImportedProofs.Secp256k1Verify.X86_64.Exit

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants caller_leave_execution)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

def testStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def skipInvalid : Instr := ⟨.jcc .e 5, 2⟩
def invalidStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩

theorem status_decoded (layout : LinkLayout) :
    [0x99, 0x9c, 0x9e].map (decodeAt layout) = [some testStatus, some skipInvalid, some invalidStatus] := by
  cases layout <;> decide +kernel

def afterTest (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem test_effect (s : Cpu) (live : s.ms = none) : step testStatus s = afterTest s := by
  simp [testStatus, afterTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

def statusRoute (s : Cpu) : Cpu :=
  if s.regs.get .rax = 0 then step skipInvalid (step testStatus s)
  else step invalidStatus (step skipInvalid (step testStatus s))

theorem status_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 10#64) = true) :
    statusRoute s = { afterTest s with
      rip := s.rip + 10#64
      regs := s.regs.set .rax (if s.regs.get .rax = 0 then 0 else 2) } := by
  unfold statusRoute
  rw [test_effect s live]
  by_cases zero : s.regs.get .rax = 0
  · rw [if_pos zero, if_pos zero]
    have same (regs : Regs) : regs.set .rax (regs.get .rax) = regs := by cases regs; rfl
    simp [skipInvalid, step, Cpu.stopped, live, afterTest, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, zero, Cpu.setRipChecked,
      BitVec.add_assoc, target]
    have done := (same s.regs).symm
    rw [show s.regs.get .rax = 0#64 from zero] at done
    exact done
  · rw [if_neg zero, if_neg zero]
    have nonzero : s.regs.get .rax ≠ 0#64 := zero
    have fallthrough : step skipInvalid (afterTest s) = {afterTest s with rip := s.rip + 5#64} := by
      simp [skipInvalid, step, Cpu.stopped, live, afterTest, Cc.eval, Flags.logic,
        Flags.fromResult, Value.isZero, Value.trunc_q, nonzero, Cpu.setRip,
        BitVec.add_assoc]
    rw [fallthrough, invalidStatus, step_mov_reg_imm .d .rax 2 (by exact live)]
    simp [afterTest, Value.writeView, Value.trunc, BitVec.add_assoc]
    rfl

def statusBranch : List Instr := [testStatus, skipInvalid]

def statusFallback : List Instr := [invalidStatus]

theorem status_branch_supported (layout : LinkLayout) :
    checkPath layout 0x99 statusBranch = true := by
  cases layout <;> decide +kernel

theorem status_fallback_supported (layout : LinkLayout) :
    checkPath layout 0x9e statusFallback = true := by
  cases layout <;> decide +kernel

theorem status_branch_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x99#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a statusBranch s) (live : (execute statusBranch s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace statusBranch s) (execute statusBranch s) :=
  path_replay (status_branch_supported layout) pc image code grants live

theorem status_fallback_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x9e#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a statusFallback s) (live : (execute statusFallback s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace statusFallback s) (execute statusFallback s) :=
  path_replay (status_fallback_supported layout) pc image code grants live


def leave : List Instr := returnCode 200#64 7

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 248#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leave body) := by
  have top : body.regs.get .rsp + 200#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leave, caller_leave_execution body 200#64 7 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 200#64 7
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 200#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 200#64 7 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


theorem leave_checked (layout : LinkLayout) : checkPath layout 0xa3 leave = true := by
  cases layout <;> decide +kernel

theorem leave_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0xa3#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a leave s) (live : (execute leave s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace leave s) (execute leave s) :=
  path_replay (leave_checked layout) pc image code grants live

end Discv5.IDVerify.X86_64
