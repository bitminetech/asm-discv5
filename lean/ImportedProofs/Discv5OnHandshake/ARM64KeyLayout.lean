import ImportedProofs.Discv5OnHandshake.ARM64Call
import ImportedProofs.Discv5OnHandshake.Loan
import Proofs.Discv5DeriveKeysARM64Frame

namespace Discv5.OnHandshake.ARM64

open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice)
open DeriveKeys.ARM64 (buffers frameSP)

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {t : Arm64.State}

theorem key_arguments (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) :
    buffers t = keyBuffers l j := by
  have args := call.args.2
  change [some (t.readReg64 (.gpr 0)), some (t.readReg64 (.gpr 1)), some (t.readReg64 (.gpr 2)), some (t.readReg64 (.gpr 3)), some (t.readReg64 (.gpr 4))] =
    [some (q.state), some (q.work + 296), some (q.slot + 72), some (q.work + 11024), some (q.work + 13064)] at args
  simp only [List.cons.injEq,Option.some.injEq,and_true] at args
  obtain ⟨scalar,peer,salt,ids,output⟩ := args
  change DeriveKeys.Buffers.mk (t.readReg64 (.gpr 0)) (t.readReg64 (.gpr 1)) (t.readReg64 (.gpr 2)) (t.readReg64 (.gpr 3)) (t.readReg64 (.gpr 4)) = _
  rw [scalar,peer,salt,ids,output,work,state,slot]
  rfl

theorem key_layout (v : l.Valid d) (bound : j < 32)
    (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) :
    DeriveKeys.ARM64.Layout t := by
  have ptr : t.sp = callSP l := call.sp
  obtain ⟨room,inside⟩ := local_slice (sp := t.sp) (depth := 2160) v (by decide) ptr
  have aligned := call.aligned
  rw [← ptr] at aligned
  refine ⟨room,aligned,?_⟩
  rw [key_arguments call work state slot]
  apply (key_loan v bound).valid v
  have eq : frameSP t - 1312#64 = t.sp - 2160#64 := by
    change t.sp - 848#64 - 1312#64 = _
    rw [BitVec.sub_sub]
    rfl
  unfold DeriveKeys.ARM64.stack
  rw [eq]
  exact inside

end Discv5.OnHandshake.ARM64
