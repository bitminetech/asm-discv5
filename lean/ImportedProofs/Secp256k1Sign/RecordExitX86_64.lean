import ImportedProofs.Secp256k1Sign.RecordSealX86_64
import Proofs.Discv5IDVerifyX86CallerABI

namespace Discv5.RecordBuild.X86_64
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open X86
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)


set_option maxRecDepth 48000
set_option maxHeartbeats 26000000

def leave : List Instr := returnCode 2120#64 7

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 2168#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leave body) := by
  have top : body.regs.get .rsp + 2120#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 2120#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leave, caller_leave_execution body 2120#64 7 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 2120#64 7
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 2120#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 2120#64 7 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


theorem exit_ops (l : LinkLayout) :
    [327,334,336,338,340,342,343,344].map (decodeAt l) =
      leave.map some := by
  cases l <;> decide +kernel

end Discv5.RecordBuild.X86_64
