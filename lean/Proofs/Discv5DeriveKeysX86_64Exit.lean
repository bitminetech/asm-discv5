import Proofs.Discv5DeriveKeysX86_64Access
import Proofs.Discv5DeriveKeysOutcome

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu}

structure ReadyToLeave (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 439#64
  stack : t.regs.get .rsp = frameSP s
  spills : Saved s t.mem
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.X86_64.stack s) (byteView s.mem) (byteView t.mem) (t.regs.get .rax)
  live : t.ms = none

structure Completed (s t : Cpu) : Prop where
  pc : t.rip = returnPC s
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.X86_64.stack s) (byteView s.mem) (byteView t.mem) (t.regs.get .rax)

theorem ReadyToLeave.finish (h : ReadyToLeave s t)
    (target : canonical (returnPC s) = true) :
    Completed s (execute leave t) := by
  have ret := restore_abi h.live target h.stack h.spills
  refine ⟨ret.pc, ret.stack, ret.registers, ret.live, ?_⟩
  rw [ret.status, ret.memory]
  exact h.outcome

def statusRoute (t : Cpu) : Cpu :=
  if t.regs.get .rax = 0 then execute statusBranch t
  else execute statusFallback (execute statusBranch t)

theorem AfterECDH.branch (e : AfterECDH s t)
    (target : canonical (s.rip + 434#64) = true) :
    execute statusBranch t = { afterTest t with
      rip := if ecdhStatus (inputs s) = 0 then s.rip + 83#64 else s.rip + 434#64 } := by
  have dst : canonical (t.rip + 360#64) = true := by rw [e.pc, BitVec.add_assoc]; exact target
  simp only [branch_effect t e.live dst, e.pc, e.accepted, BitVec.add_assoc, BitVec.reduceAdd]

theorem Resumed.rejected (e : Resumed s t) (bad : ecdhStatus (inputs s) ≠ 0)
    (target : canonical (s.rip + 434#64) = true) :
    ReadyToLeave s (statusRoute t) := by
  have no := e.payload
  rw [if_neg bad] at no
  have reject := mt e.accepted.mp bad
  rw [statusRoute, if_neg reject, e.toAfterECDH.branch target, if_neg bad,
    invalid_effect _ (by exact e.live)]
  refine ⟨?_, ?_, e.spills, Outcome.rejected no ?_ e.outside, e.live⟩
  · change s.rip + 434#64 + 5#64 = _
    rw [BitVec.add_assoc]
    rfl
  · simp [afterTest, Regs.get_set_ne, e.stack]
  · simp [Regs.get_set_same]

end Discv5.DeriveKeys.X86_64
