import Models.Discv5OnWhoareyou
import Proofs.Discv5IDVerifyX86Tail
import Proofs.Secp256k1PublicKey.X86Equal

namespace Discv5.OnWhoareyou.X86_64
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.X86_64
open Crypto.Baseline (CallAccess)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open X86
open Discv5.IDVerify.X86_64 (testStatus afterTest test_effect)


def jump : Instr := ⟨.jcc .ne 0x1e3,6⟩

theorem decoded : gate = check ++ branch ∧ Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk check = some testStatus ∧
    Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk branch = some jump := by decide +kernel

def checkDraw (s : Cpu) := step jump (step testStatus s)

theorem effect (s : Cpu) (start : Val) (pc : s.rip = start + 0x65#64)
    (live : s.ms = none) (target : canonical (start + 0x251#64) = true) :
    (checkDraw s).rip = start + (if s.regs.get .rax = 0#64 then 0x6e#64 else 0x251#64) ∧
    (checkDraw s).mem = s.mem := by
  rw [checkDraw,test_effect s live]
  by_cases h : s.regs.get .rax = 0#64 <;>
    simp [jump,step,Cpu.stopped,live,afterTest,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,
      Value.trunc_q,h,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,target]

theorem one_draw {base : BitVec 64} (c : Call base) (env : c.Environment)
    (start : BitVec 64) (link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = start + 0x65#64)
    (target : canonical (start + 0x251#64) = true) :
    ∃ out events, specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧ specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess (specification.scope c) a) ∧
      (checkDraw out).rip =
        start + (if (ethlibDerive (inputValue c.cpu)).isSome then 0x6e#64 else 0x251#64) ∧
      (checkDraw out).mem = out.mem := by
  have complete : specification.Complete := secp256k1_public_key.equal.referenceAndSafety
  obtain ⟨out,events,run,bound,post,safe⟩ := complete c env
  have result : ScheduledResult c out := post
  have done := effect out start (result.returns.trans link) result.live target
  refine ⟨out,events,run,bound,post,safe,?_,done.2⟩
  rw [done.1,result.status,← derive_eq_ethlib]
  cases derive (inputValue c.cpu) <;> rfl

end Discv5.OnWhoareyou.X86_64
