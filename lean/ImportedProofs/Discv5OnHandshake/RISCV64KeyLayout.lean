import ImportedProofs.Discv5OnHandshake.RISCV64Call
import ImportedProofs.Discv5OnHandshake.Loan
import Proofs.Discv5DeriveKeysRISCV64Frame

namespace Discv5.OnHandshake.RISCV64

open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice)
open DeriveKeys.RISCV64 (buffers frameSP)
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {t : Machine} {s : CPU}

theorem key_arguments (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (regs : RegistersAgree t s) :
    buffers s = keyBuffers l j := by
  have args := call.args.2
  change [t.regs.get? .x10, t.regs.get? .x11, t.regs.get? .x12, t.regs.get? .x13, t.regs.get? .x14] =
    [some (q.state), some (q.work + 296), some (q.slot + 72), some (q.work + 11024), some (q.work + 13064)] at args
  have eq10 : (t.regs.get? .x10).map id = some (s.reg 10) := regs.gprs 10
  simp only [Option.map_id,id_eq] at eq10
  have eq11 : (t.regs.get? .x11).map id = some (s.reg 11) := regs.gprs 11
  simp only [Option.map_id,id_eq] at eq11
  have eq12 : (t.regs.get? .x12).map id = some (s.reg 12) := regs.gprs 12
  simp only [Option.map_id,id_eq] at eq12
  have eq13 : (t.regs.get? .x13).map id = some (s.reg 13) := regs.gprs 13
  simp only [Option.map_id,id_eq] at eq13
  have eq14 : (t.regs.get? .x14).map id = some (s.reg 14) := regs.gprs 14
  simp only [Option.map_id,id_eq] at eq14
  rw [eq10,eq11,eq12,eq13,eq14] at args
  simp only [List.cons.injEq,Option.some.injEq,and_true] at args
  obtain ⟨scalar,peer,salt,ids,output⟩ := args
  change DeriveKeys.Buffers.mk (s.reg 10) (s.reg 11) (s.reg 12) (s.reg 13) (s.reg 14) = _
  rw [scalar,peer,salt,ids,output,work,state,slot]
  rfl

theorem key_layout (v : l.Valid d) (bound : j < 32)
    (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (regs : RegistersAgree t s) :
    DeriveKeys.RISCV64.Layout s := by
  have ptr : s.reg 2 = callSP l := by
    have sp : (t.regs.get? .x2).map id = some (s.reg 2) := regs.gprs 2
    rw [Option.map_id,call.sp] at sp
    exact (Option.some.inj sp).symm
  obtain ⟨room,inside⟩ := local_slice (sp := s.reg 2) (depth := 2256) v (by decide) ptr
  have aligned := call.aligned
  rw [← ptr] at aligned
  refine ⟨room,aligned,?_⟩
  rw [key_arguments call work state slot regs]
  apply (key_loan v bound).valid v
  have eq : frameSP s - 1392#64 = s.reg 2 - 2256#64 := by
    change s.reg 2 - 864#64 - 1392#64 = _
    rw [BitVec.sub_sub]
    rfl
  unfold DeriveKeys.RISCV64.stack
  rw [eq]
  exact inside

end Discv5.OnHandshake.RISCV64
