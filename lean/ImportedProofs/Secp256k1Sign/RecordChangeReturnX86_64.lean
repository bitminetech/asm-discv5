import ImportedProofs.Secp256k1Sign.RecordChangeOpenX86_64
import Proofs.Discv5IDVerifyX86CallerABI

namespace Discv5.RecordChange.X86_64
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open X86
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)


set_option maxRecDepth 48000
set_option maxHeartbeats 26000000

def leave : List Instr := returnCode 8#64 4

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 56#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leave body) := by
  have top : body.regs.get .rsp + 8#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leave, caller_leave_execution body 8#64 4 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 8#64 4
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 8#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 8#64 4 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


theorem exit_ops : [152,156,158,160,162,164,165,166].map decodeAt = leave.map some := by
  decide +kernel

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

def restoreArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbp 496),7⟩, move .rsi .r12,⟨.mov .d (.reg .rdx) (.imm 1544),5⟩]

theorem tail_decoded :
    decodeAt 70 = some ⟨.jmp (.rel 24),2⟩ ∧
    decodeAt 105 = some (move .rdi .rbp) ∧ decodeAt 118 = some (move .rdi .r15) ∧
    decodeAt 126 = some ⟨.jmp (.rel 24),2⟩ ∧
    [132,139,142].map decodeAt = restoreArgs.map some := by decide +kernel

theorem skip (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 26) = true) :
    step ⟨.jmp (.rel 24),2⟩ s = {s with rip := s.rip + 26} := by
  have dst : s.rip + BitVec.ofNat 64 2 + 24 = s.rip + 26 := by rw [BitVec.add_assoc];rfl
  rw [step_jmp_rel 24 live (dst.symm ▸ target),dst]

theorem restore_args (s : Cpu) (live : s.ms = none) :
    let t := execute restoreArgs s
    t.rip = s.rip + 15 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem ∧
    t.regs.rdi = s.regs.rbp + 496 ∧ t.regs.rsi = s.regs.r12 ∧ t.regs.rdx = 1544 := by
  simp only [execute,restoreArgs,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl,move_effect _ .rsi .r12 (by exact live),
    step_mov_reg_imm .d .rdx 1544 (by exact live)]
  simp [live,Ea.offset,fromReg,Value.writeView,Value.trunc,Regs.get,Regs.set,BitVec.add_assoc]
  decide

end Discv5.RecordChange.X86_64
