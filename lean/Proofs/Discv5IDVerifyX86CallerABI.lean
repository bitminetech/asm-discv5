import Proofs.Poly1305.X86CallerFrame

namespace Discv5.IDVerify.X86_64.CallerABI
open X86
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)

def returnPC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

structure Returned (s body out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = body.regs.get .rax
  memory : out.mem = body.mem
  live : out.ms = none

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

end Discv5.IDVerify.X86_64.CallerABI
