import Proofs.Discv5ShellReceiveX86_64LinuxDispatch

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (call_effect read_write_word writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def callConfirmClock : Instr := ⟨.call (.rel (-845)), 5⟩

def confirmClock (s u : Cpu) : Cpu :=
  (u.push .q (s.rip + 173)).setRip (clockBase s.rip)

theorem confirm_clock_call {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨40, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u) :
    let child := confirmClock s u
    Replay s.rip (continuation s) s.regs.rsp u [.user (observe u callConfirmClock)] [] child ∧
      Discv5.ShellNow.X86_64.Linux.Entry g child ∧ Frame s child ∧
      child.regs.rsp = s.regs.rsp - 224 ∧
      Discv5.ShellNow.X86_64.Linux.continuation child = s.rip + 173 ∧
      LocalFrame s u.mem child.mem := by
  have branchTarget : u.rip + 5#64 + (-845) = clockBase s.rip := by
    rw [pc]
    simp [pcAt, offsets, clockBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  have canon : canonical (u.rip + 5#64 + (-845)) = true := by
    rw [branchTarget]
    exact clock_target_canonical e
  have executed : step callConfirmClock u = confirmClock s u := by
    unfold callConfirmClock
    rw [call_effect _ _ live canon, branchTarget, pc]
    simp only [confirmClock, pcAt, offsets, BitVec.add_assoc]
    rfl
  have childSp : (confirmClock s u).regs.rsp = s.regs.rsp - 224 := by
    change u.regs.rsp - 8#64 = _
    rw [sp, BitVec.sub_sub]
    rfl
  have childLink : Discv5.ShellNow.X86_64.Linux.continuation (confirmClock s u) = s.rip + 173 :=
    read_write_word _ _ _
  have childFrame : Frame s (confirmClock s u) := by
    intro addr outside
    change (u.mem.writeSize .q (u.regs.rsp - 8) (s.rip + 173)).read addr = s.mem.read addr
    unfold Mem.writeSize
    rw [writeN_outside, stable addr outside]
    intro j fit same
    change j < 8 at fit
    have inside := stack_span e (width := 224) (off := 0) (i := j) (by decide) (by omega)
    rw [sp, BitVec.sub_sub] at same
    exact outside (.inl (same ▸ (by simpa only [BitVec.add_zero] using inside)))
  have childEntry := clock_entry e (by exact live) childFrame rfl childSp (.inr childLink)
  have writes : (confirmClock s u).mem = u.mem.writeSize .q (s.regs.rsp - 224) (s.rip + 173) := by
    change u.mem.writeSize .q (u.regs.rsp - 8) (s.rip + 173) = _
    rw [sp, BitVec.sub_sub]
    rfl
  exact ⟨ordinary_step e ⟨40, by decide⟩ _ rfl live stable pc executed, childEntry, childFrame,
    childSp, childLink, by rw [writes]; exact local_call_store e _ _⟩

def compareConfirmClock : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp}), 4⟩
def branchConfirmed : Instr := ⟨.jcc .ae 140, 6⟩

def comparedConfirm (u : Cpu) : Cpu := step compareConfirmClock u
def confirmedTarget (s u : Cpu) (deadline : Val) : Cpu := {(comparedConfirm u) with
  rip := (if deadline.toNat ≤ u.regs.rax.toNat then pcAt s.rip ⟨77, by decide⟩ else pcAt s.rip ⟨43, by decide⟩)}

theorem confirm_clock_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨41, by decide⟩) (live : u.ms = none)
    (ptr : u.regs.rbp = s.regs.rsi) (stable : Frame s u) :
    let v := confirmedTarget s u deadline.toBitVec
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u compareConfirmClock), .user (observe (comparedConfirm u) branchConfirmed)] [] v ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u compareConfirmClock), .user (observe (comparedConfirm u) branchConfirmed)] := by
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have a : comparedConfirm u = {u with
      rip := pcAt s.rip ⟨42, by decide⟩
      flags := Flags.sub .q u.regs.rax deadline.toBitVec u.flags} := by
    simp [comparedConfirm, compareConfirmClock, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.setRip, Regs.get,
      Value.trunc, Size.mask, ptr, full, pc, pcAt, offsets, BitVec.add_assoc, deadline_word e stable]
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u compareConfirmClock)] [] (comparedConfirm u) :=
    ordinary_step e ⟨41, by decide⟩ _ rfl live stable pc rfl
  have runB := conditional_step e (u := comparedConfirm u) ⟨42, by decide⟩
    ⟨77, by decide⟩ ⟨43, by decide⟩ .ae 140 6 rfl
    (by simp [pcAt, offsets, BitVec.add_assoc]) (by simp [pcAt, offsets, BitVec.add_assoc])
    (by rw [a]) (by simpa [a]) (by simpa [Frame, a] using stable)
  refine ⟨?_, ?_⟩
  · have selected : Cc.ae.eval (comparedConfirm u).flags = decide (deadline.toBitVec.toNat ≤ u.regs.rax.toNat) := by
      rw [a]
      exact jae_sub _ _ _
    rw [selected] at runB
    simpa [branchConfirmed, confirmedTarget] using runA.append runB
  · have inside : TraceWithin s
        [.user (observe u compareConfirmClock), .user (observe (comparedConfirm u) branchConfirmed)] := by
      intro obs listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · have span : ReadsSpan s s.regs.rsi 8 := by
          intro i fit
          exact .inr (.inr (.inr (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit)))
        exact ⟨parent_fetch_within (length := 4) e pc (by decide),
          AccessWithin.readOnly (by simp [observe, compareConfirmClock, Ea.addr, Ea.offset, Regs.get, Size.bytes, ptr])
            rfl span⟩
      · have site : (comparedConfirm u).rip = pcAt s.rip ⟨42, by decide⟩ := by rw [a]
        exact ⟨parent_fetch_within (length := 6) e site (by decide), AccessWithin.noData rfl rfl⟩
    refine ⟨?_, ?_, ?_, ?_, inside⟩
    all_goals simp [confirmedTarget, a, live, Flags.sub, Flags.fromResult]

def clearFiniteInterval : Instr := ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩
def nullTimeout : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
def retryPoll : Instr := ⟨.jmp (.rel (-101)), 2⟩
def unarmedInterval (u : Cpu) : Cpu := step clearFiniteInterval u
def nulledTimeout (u : Cpu) : Cpu := step nullTimeout (unarmedInterval u)
def retryPollStart (u : Cpu) : Cpu := step retryPoll (nulledTimeout u)

theorem unarmed_poll_setup {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨43, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let v := retryPollStart u
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u clearFiniteInterval), .user (observe (unarmedInterval u) nullTimeout),
        .user (observe (nulledTimeout u) retryPoll)] [] v ∧
      v.rip = pcAt s.rip ⟨24, by decide⟩ ∧ v.mem = u.mem ∧ v.regs = {u.regs with r14 := 0, rdx := 0}
      ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u clearFiniteInterval), .user (observe (unarmedInterval u) nullTimeout),
        .user (observe (nulledTimeout u) retryPoll)] := by
  have a : (unarmedInterval u).rip = pcAt s.rip ⟨44, by decide⟩ ∧
      (unarmedInterval u).ms = none ∧ (unarmedInterval u).mem = u.mem ∧
      (unarmedInterval u).regs = {u.regs with r14 := 0} ∧ (unarmedInterval u).flags.df = u.flags.df := by
    simp [unarmedInterval, clearFiniteInterval, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Flags.logic, Flags.fromResult, pc, pcAt, offsets, BitVec.add_assoc]
  obtain ⟨ap, al, am, ag, af⟩ := a
  have b : (nulledTimeout u).rip = pcAt s.rip ⟨45, by decide⟩ ∧
      (nulledTimeout u).ms = none ∧ (nulledTimeout u).mem = u.mem ∧
      (nulledTimeout u).regs = {u.regs with r14 := 0, rdx := 0} ∧ (nulledTimeout u).flags.df = u.flags.df := by
    simp [nulledTimeout, nullTimeout, step, Cpu.stopped, al, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Flags.logic, Flags.fromResult, ap, pcAt, offsets, BitVec.add_assoc, am, ag, af]
  obtain ⟨bp, bl, bm, bg, bf⟩ := b
  have target : (nulledTimeout u).rip + 2#64 + (-101) = pcAt s.rip ⟨24, by decide⟩ := by
    rw [bp]
    simp [pcAt, offsets, BitVec.add_assoc]
  have canon : canonical ((nulledTimeout u).rip + 2#64 + (-101)) = true := by
    rw [target]
    exact (e.codeGrant _ (.inl (inText e.codeValid ⟨24, by decide⟩))).2
  have c : retryPollStart u = {(nulledTimeout u) with rip := pcAt s.rip ⟨24, by decide⟩} := by
    unfold retryPollStart retryPoll
    rw [step_jmp_rel (-101) bl canon, target]
  have ra : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u clearFiniteInterval)] [] (unarmedInterval u) :=
    ordinary_step e ⟨43, by decide⟩ _ rfl live stable pc rfl
  have rb : Replay s.rip (continuation s) s.regs.rsp (unarmedInterval u)
      [.user (observe (unarmedInterval u) nullTimeout)] [] (nulledTimeout u) :=
    ordinary_step e ⟨44, by decide⟩ _ rfl al (by simpa [Frame, am] using stable) ap rfl
  have rc : Replay s.rip (continuation s) s.regs.rsp (nulledTimeout u)
      [.user (observe (nulledTimeout u) retryPoll)] [] (retryPollStart u) :=
    ordinary_step e ⟨45, by decide⟩ _ rfl bl (by simpa [Frame, bm] using stable) bp rfl
  have inside : TraceWithin s
      [.user (observe u clearFiniteInterval), .user (observe (unarmedInterval u) nullTimeout),
        .user (observe (nulledTimeout u) retryPoll)] := by
    intro obs listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 2) e ap (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 2) e bp (by decide), AccessWithin.noData rfl rfl⟩
  exact ⟨ra.append (rb.append rc), by simp [c, bm, bg, bl, bf, inside]⟩

end Discv5.ShellReceive.X86_64.Linux
