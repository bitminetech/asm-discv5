import Proofs.Discv5ShellReceiveX86_64WindowsNativePublic

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.X86_64.Linux
  (erase eraseMemory erase_eq_nonmemory eraseMemory_writeN eraseMemory_write)
open Discv5.ShellNow.X86_64.Windows
  (Grants Completion Finished loaded cleared divisor divided released finished returned returned_pc returned_memory
    called_sp called_mem continuation trace_public finished_unique)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "commute_register" hm:ident : tactic =>
  `(tactic| (
    have memorySame := $hm
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Operand.isMem, wellFormed2, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Cpu.getReg, Cpu.mdHi,
      Regs.set, Regs.get, erase]
    split <;> try rfl
    all_goals try dsimp only []
    all_goals try rw [memorySame]
    all_goals (repeat first | (split <;> simp_all [Cpu.halt, Cpu.stopped, memorySame]) | rfl)
  ))

private theorem clock_xor_public {h : Val → Bool} {s t : Cpu} (same : erase h s = erase h t) :
    erase h (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s) =
      erase h (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ t) := by
  rw [erase_eq_nonmemory same]
  have hm := congrArg Cpu.mem same
  change eraseMemory h s.mem = eraseMemory h t.mem at hm
  commute_register hm

private theorem clock_mov_public {h : Val → Bool} {s t : Cpu} (same : erase h s = erase h t) :
    erase h (step ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩ s) =
      erase h (step ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩ t) := by
  rw [erase_eq_nonmemory same]
  have hm := congrArg Cpu.mem same
  change eraseMemory h s.mem = eraseMemory h t.mem at hm
  commute_register hm

private theorem clock_div_public {h : Val → Bool} {s t : Cpu} (same : erase h s = erase h t) :
    erase h (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s) =
      erase h (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ t) := by
  rw [erase_eq_nonmemory same]
  have hm := congrArg Cpu.mem same
  change eraseMemory h s.mem = eraseMemory h t.mem at hm
  commute_register hm

private theorem clock_home_public {h : Val → Bool} {m n : Mem}
    (same : eraseMemory h m = eraseMemory h n) (rsp : Val) (c : Completion) :
    eraseMemory h (c.writeHome rsp m) = eraseMemory h (c.writeHome rsp n) := by
  unfold Completion.writeHome
  induction c.homeWrites generalizing m n with
  | nil => exact same
  | cons pair more ih =>
    obtain ⟨i, value⟩ := pair
    exact ih (eraseMemory_write _ _ _ same _ _)

private theorem clock_returned_public {h : Val → Bool} {s t : Cpu}
    (api : Val) (c : Completion) (same : erase h s = erase h t) :
    erase h (returned api c s) = erase h (returned api c t) := by
  have mem := congrArg Cpu.mem same
  rw [erase_eq_nonmemory same]
  have output : eraseMemory h (returned api c s).mem =
      eraseMemory h (returned api c { s with mem := t.mem }).mem := by
    rw [returned_memory, returned_memory, called_mem, called_mem]
    exact eraseMemory_writeN _ _ _ (clock_home_public
      (eraseMemory_writeN _ _ _ mem _ _ 8) _ c) _ _ 8
  have rip := returned_pc api c s
  have rip₂ := returned_pc api c { s with mem := t.mem }
  unfold erase returned
  unfold returned at output rip rip₂
  simp only [Completion.finish, Cpu.setRip] at output rip rip₂ ⊢
  rw [rip, rip₂, output]
  rfl

private theorem clock_finished_public {h : Val → Bool} {s t : Cpu}
    (api : Val) (c : Completion) (same : erase h s = erase h t)
    (ret : continuation s = continuation t) :
    erase h (finished api c s) = erase h (finished api c t) := by
  have hret := clock_returned_public api c same
  have sameRIP : s.rip = t.rip := (show (erase h s).rip = (erase h t).rip from congrArg Cpu.rip same)
  have sameSP : s.regs.rsp = t.regs.rsp := (show (erase h s).regs.rsp = (erase h t).regs.rsp from
    congrArg (fun x : Cpu => x.regs.rsp) same)
  have hload : erase h (loaded api c s) = erase h (loaded api c t) := by
    unfold loaded
    rw [sameRIP]
    exact congrArg (fun u : Cpu => (u.setReg .q .rax c.value).setRip (t.rip + 19)) hret
  have hdiv := clock_div_public (clock_mov_public (clock_xor_public hload))
  change erase h (divided api c s) = erase h (divided api c t) at hdiv
  unfold finished released
  rw [ret, sameRIP, sameSP]
  exact congrArg (fun u : Cpu =>
    ((((u.setFlags (Flags.add .q u.regs.rsp 40 u.flags)).setReg .q .rsp
      (u.regs.rsp + 40)).setRip (t.rip + 33)).setReg .q .rsp (t.regs.rsp + 8)).setRip
      (continuation t)) hdiv

theorem clock_public {h : Val → Bool} {g : Grants} {s t u v : Cpu} {api trace other}
    (c : Completion) (same : erase h s = erase h u) (ret : continuation s = continuation u)
    (leftEntry : Discv5.ShellNow.X86_64.Windows.Entry g api s)
    (rightEntry : Discv5.ShellNow.X86_64.Windows.Entry g api u)
    (left : Finished api c s t trace) (right : Finished api c u v other) :
    trace = other ∧ erase h t = erase h v := by
  obtain ⟨rfl, rfl⟩ := finished_unique leftEntry c left
  obtain ⟨rfl, rfl⟩ := finished_unique rightEntry c right
  exact ⟨trace_public leftEntry rightEntry
    ⟨(show (erase h s).rip = (erase h u).rip from congrArg Cpu.rip same),
      (show (erase h s).regs.rsp = (erase h u).regs.rsp from congrArg (fun x : Cpu => x.regs.rsp) same), ret, rfl, rfl, rfl⟩,
    clock_finished_public api c same ret⟩

end Discv5.ShellReceive.X86_64.Windows
