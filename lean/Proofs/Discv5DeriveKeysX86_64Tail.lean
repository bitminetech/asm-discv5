import Proofs.Discv5DeriveKeysX86_64Publish
import ImportedProofs.Secp256k1Verify.X86_64.Exit

namespace Discv5.DeriveKeys.X86_64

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
def jumpInvalid : Instr := ⟨.jcc .ne 351, 6⟩
def skipInvalid : Instr := ⟨.jmp (.rel 5), 2⟩
def invalidStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def afterTest (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem test_effect (s : Cpu) (live : s.ms = none) : step testStatus s = afterTest s := by
  simp [testStatus, afterTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

def statusBranch : List Instr := [testStatus, jumpInvalid]
def statusFallback : List Instr := [invalidStatus]
def successJump : List Instr := [skipInvalid]

theorem branch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 360#64) = true) :
    execute statusBranch s = { afterTest s with
      rip := if s.regs.get .rax = 0 then s.rip + 9#64 else s.rip + 360#64 } := by
  change step jumpInvalid (step testStatus s) = _
  rw [test_effect s live]
  by_cases zero : s.regs.get .rax = 0#64 <;>
    simp [jumpInvalid, step, Cpu.stopped, live, afterTest, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, zero, Cpu.setRipChecked, Cpu.setRip,
      BitVec.add_assoc, target]

theorem invalid_effect (s : Cpu) (live : s.ms = none) :
    execute statusFallback s = {s with rip := s.rip + 5#64, regs := s.regs.set .rax 2} := by
  change step invalidStatus s = _
  rw [invalidStatus, step_mov_reg_imm .d .rax 2 live]
  rfl

theorem skip_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 7#64) = true) :
    execute successJump s = {s with rip := s.rip + 7#64} := by
  have ok : canonical (s.rip + BitVec.ofNat 64 2 + 5) = true := by rw [BitVec.add_assoc]; exact target
  change step skipInvalid s = _
  rw [skipInvalid, step_jmp_rel 5 live ok, BitVec.add_assoc]
  rfl

theorem status_checked (layout : LinkLayout) :
    checkPath layout 0x4a statusBranch = true ∧
      checkPath layout 0x1b0 successJump = true ∧
      checkPath layout 0x1b2 statusFallback = true := by
  cases layout <;> decide +kernel

def leave : List Instr := returnCode 760#64 7

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 808#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leave body) := by
  have top : body.regs.get .rsp + 760#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 760#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leave, caller_leave_execution body 760#64 7 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 760#64 7
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 760#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 760#64 7 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


theorem leave_checked (layout : LinkLayout) : checkPath layout 0x1b7 leave = true := by
  cases layout <;> decide +kernel

theorem leave_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x1b7#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a leave s) (live : (execute leave s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace leave s) (execute leave s) :=
  path_replay (leave_checked layout) pc image code grants live

end Discv5.DeriveKeys.X86_64
