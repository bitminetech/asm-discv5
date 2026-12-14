import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeGuard

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

inductive AuthCompletion where
  | message | who

def AuthCompletion.offset : AuthCompletion → Nat
  | .message => 378 | .who => 418

def AuthCompletion.site : AuthCompletion → Site
  | .message => sites5[16] | .who => sites6[9]

def AuthCompletion.delta : AuthCompletion → BitVec 64
  | .message => 158 | .who => 118

def AuthCompletion.step (kind : AuthCompletion) (s : CPU) : CPU :=
  (⟨.jump kind.delta, 2⟩ : Instruction).step s

theorem auth_completion_executed (kind : AuthCompletion) {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 kind.offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [kind.site] (kind.step s) ∧
    (kind.step s).pc = linkedAddress linked + 536#64 ∧
    (kind.step s).mem = s.mem ∧ (kind.step s).regs = s.regs := by
  have site : siteAt linked kind.offset = some kind.site := by cases kind <;> cases linked <;> rfl
  have op : scalarOp kind.site.instr = some (.jump kind.delta) := by cases kind <;> rfl
  have valid : validOperands (.jump kind.delta) = true := by cases kind <;> decide +kernel
  have path := local_step site op valid pc loaded exec (fun _ h => False.elim (List.not_mem_nil h))
  have width : kind.site.encoding.width = 2 := by cases kind <;> rfl
  rw [width] at path
  refine ⟨path, ?_, rfl, rfl⟩
  change s.pc + kind.delta = _
  rw [pc, BitVec.add_assoc]
  cases kind <;> rfl

end Discv5.PacketDecode.RISCV64
