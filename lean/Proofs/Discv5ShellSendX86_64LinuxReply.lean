import Proofs.Discv5ShellSendX86_64LinuxReturn

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def compareStatus (u : Cpu) : Cpu :=
  {u with flags := Flags.sub .q u.regs.rax (-4095#64) u.flags, rip := u.rip + 6}

def replyBranch (c : SendCompletion) (u : Cpu) : Cpu :=
  let v := compareStatus u
  v.setRip (v.rip + 2 + if replyError c.reply then 2 else 0)

def positiveReply (v : Cpu) : Cpu := v.setRip (v.rip + 2 + 11)

def movedErrno (v : Cpu) : Cpu :=
  {v with regs := {v.regs with r13 := v.regs.rax}, rip := v.rip + 3}

def negativeReply (v : Cpu) : Cpu :=
  let u := movedErrno v
  {u with
    regs := {u.regs with r13 := -u.regs.r13}
    flags := Flags.neg .q u.regs.r13 u.flags
    rip := u.rip + 3}

theorem reply_positive_prepared {s u : Cpu} (p : Prepared s u) :
    Prepared s (positiveReply u) :=
  ⟨p.live, p.frame, p.stack, p.context, p.action, p.event⟩

theorem reply_negative_prepared {s u : Cpu} (p : Prepared s u) :
    Prepared s (negativeReply u) :=
  ⟨p.live, p.frame, p.stack, p.context, p.action, p.event⟩

theorem reply_positive_mem (u : Cpu) : (positiveReply u).mem = u.mem := rfl

theorem reply_negative_mem (u : Cpu) : (negativeReply u).mem = u.mem := rfl

theorem syscall_resume {s v : Cpu} (c : SendCompletion) (prep : Prepared s v) :
    Prepared s (completeSend c (syscallSetup s v 7)) ∧
      (completeSend c (syscallSetup s v 7)).rip = pcAt s.rip ⟨31, by decide⟩ := by
  refine ⟨⟨prep.live, prep.frame, prep.stack, prep.context, prep.action, prep.event⟩, ?_⟩
  change s.rip + 117#64 + 2#64 = s.rip + 119#64
  rw [BitVec.add_assoc]
  rfl

theorem reply_branch_step {g : Grants} {table socket action request s u}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s u)
    (valid : c.reply.Valid .linux request) (cap : request.payload.length ≤ 1280)
    (rax : u.regs.rax = replyRegister c.reply) (pc : u.rip = pcAt s.rip ⟨31, by decide⟩) :
    ∃ trace, Replay c s.rip (continuation s) u trace [] (replyBranch c u) ∧ trace.length = 2 ∧ trace = replyCheckTrace s := by
  have live : (compareStatus u).ms = none := prep.live
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.imm (-4095#64)), 6⟩ u = compareStatus u := by
    rw [step_cmp_reg_imm .q .rax (-4095#64) prep.live]
    simp [compareStatus, Cpu.getReg, Regs.get, Value.trunc_q]
  have next : (compareStatus u).rip = pcAt s.rip ⟨32, by decide⟩ := by
    unfold compareStatus
    rw [pc]
    change s.rip + 119#64 + 6#64 = s.rip + 125#64
    rw [BitVec.add_assoc]
    rfl
  have canon : canonical ((compareStatus u).rip + 2#64 + 2#64) = true := by
    rw [next]
    change canonical (s.rip + 125#64 + 2#64 + 2#64) = true
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact canonical_site e ⟨34, by decide⟩
  have cond : Cc.ae.eval (compareStatus u).flags = replyError c.reply := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095#64) u.flags) = _
    rw [rax]
    exact native_reply_branch valid cap u.flags
  have branch : step ⟨.jcc .ae 2, 2⟩ (compareStatus u) = replyBranch c u := by
    rw [step_jcc .ae 2 live (fun _ => canon), cond]
    cases h : replyError c.reply <;> simp [replyBranch, h, Cpu.setRip]
  have first := userStep e c ⟨31, by decide⟩ _ rfl prep.live prep.frame pc cmp
  have second := userStep e c ⟨32, by decide⟩ _ rfl live prep.frame next branch
  refine ⟨_, first.append second, rfl, ?_⟩
  simp [replyCheckTrace, plain, ordinaryAt, observe, pc, next, pcAt, linuxOffsets]

theorem reply_success_step {g : Grants} {table socket action s u}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s u)
    (pc : u.rip = pcAt s.rip ⟨33, by decide⟩) :
    (∃ trace, Replay c s.rip (continuation s) u trace [] (positiveReply u) ∧ trace.length = 1 ∧ trace = replySuccessTrace s) ∧
    (positiveReply u).rip = pcAt s.rip ⟨37, by decide⟩ := by
  have target : u.rip + 2#64 + 11#64 = pcAt s.rip ⟨37, by decide⟩ := by
    rw [pc]
    change s.rip + 127#64 + 2#64 + 11#64 = s.rip + 140#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (u.rip + 2#64 + 11#64) = true := by
    rw [target]
    exact canonical_site e ⟨37, by decide⟩
  have exec : step ⟨.jmp (.rel 11), 2⟩ u = positiveReply u := by
    simp [step, Cpu.stopped, prep.live, Cpu.setRipChecked, Cpu.setRip, positiveReply, canon]
  refine ⟨⟨_, userStep e c ⟨33, by decide⟩ _ rfl prep.live prep.frame pc exec, rfl, ?_⟩, target⟩
  simp [replySuccessTrace, ordinaryAt, observe, pc, pcAt, linuxOffsets]

theorem reply_error_step {g : Grants} {table socket action s u}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s u)
    (pc : u.rip = pcAt s.rip ⟨34, by decide⟩) :
    (∃ trace, Replay c s.rip (continuation s) u trace [] (negativeReply u) ∧ trace.length = 2 ∧ trace = replyErrorTrace s) ∧
    (negativeReply u).rip = pcAt s.rip ⟨36, by decide⟩ ∧
    (negativeReply u).regs.r13 = -u.regs.rax := by
  have save : step ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩ u = movedErrno u := by
    rw [step_mov_reg_reg .q .r13 .rax prep.live]
    simp [movedErrno, Regs.set, Regs.get, Cpu.getReg, Value.trunc_q, Value.writeView_q]
  have live : (movedErrno u).ms = none := prep.live
  have neg : step ⟨.un .neg .q (.reg .r13), 3⟩ (movedErrno u) = negativeReply u := by
    simp [step, Cpu.stopped, prep.live, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Regs.set, Regs.get, Value.trunc_q, Value.writeView_q,
      Flags.subResult, negativeReply, movedErrno]
  have afterMove : (movedErrno u).rip = pcAt s.rip ⟨35, by decide⟩ := by
    unfold movedErrno
    rw [pc]
    change s.rip + 129#64 + 3#64 = s.rip + 132#64
    rw [BitVec.add_assoc]
    rfl
  have done : (negativeReply u).rip = pcAt s.rip ⟨36, by decide⟩ := by
    change (movedErrno u).rip + 3#64 = _
    rw [afterMove]
    change s.rip + 132#64 + 3#64 = s.rip + 135#64
    rw [BitVec.add_assoc]
    rfl
  have first := userStep e c ⟨34, by decide⟩ _ rfl prep.live prep.frame pc save
  have second := userStep e c ⟨35, by decide⟩ _ rfl live prep.frame afterMove neg
  refine ⟨⟨_, first.append second, rfl, ?_⟩, done, rfl⟩
  simp [replyErrorTrace, plain, ordinaryAt, observe, pc, afterMove, pcAt, linuxOffsets]

end Discv5.ShellSend.X86_64.Linux
