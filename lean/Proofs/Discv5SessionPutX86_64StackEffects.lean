import Proofs.Discv5SessionPutX86_64CompareLift
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem own_stack_effect (s : Cpu) {i : Instr} (member : i ∈ instructions) (h : stackChanging i = true) :
    (step i s).regs.rsp = s.regs.rsp ∨
    ((observe s i).write = some (s.regs.rsp - 8#64, 8) ∧ (step i s).regs.rsp = s.regs.rsp - 8#64) ∨
    ((observe s i).read = some (s.regs.rsp, 8) ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) ∨ StackAdjustment i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals try { right; right; right; simp [StackAdjustment] }
  all_goals simp only [observe, step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setReg,
    Cpu.push, Cpu.popValue, Cpu.readMem, Cpu.writeMem, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView_q, Operand.locked, Op.lockIllegal, Op.anyLocked,
    Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
  all_goals repeat' first | rfl | split | solve | simp_all

theorem find_stack_effect (s : Cpu) {i : Instr} (member : i ∈ Discv5.SessionFind.X86_64.instructions) (h : stackChanging i = true) :
    (step i s).regs.rsp = s.regs.rsp ∨
    ((observe s i).write = some (s.regs.rsp - 8#64, 8) ∧ (step i s).regs.rsp = s.regs.rsp - 8#64) ∨
    ((observe s i).read = some (s.regs.rsp, 8) ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) ∨ StackAdjustment i := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals try { right; right; right; simp [StackAdjustment] }
  all_goals simp only [observe, step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setReg,
    Cpu.push, Cpu.popValue, Cpu.readMem, Cpu.writeMem, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView_q, Operand.locked, Op.lockIllegal, Op.anyLocked,
    Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
  all_goals repeat' first | rfl | split | solve | simp_all

theorem equal_stack_effect (s : Cpu) {i : Instr} (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) (h : stackChanging i = true) :
    (step i s).regs.rsp = s.regs.rsp ∨
    ((observe s i).write = some (s.regs.rsp - 8#64, 8) ∧ (step i s).regs.rsp = s.regs.rsp - 8#64) ∨
    ((observe s i).read = some (s.regs.rsp, 8) ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) ∨ StackAdjustment i := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals try { right; right; right; simp [StackAdjustment] }
  all_goals simp only [observe, step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setReg,
    Cpu.push, Cpu.popValue, Cpu.readMem, Cpu.writeMem, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView_q, Operand.locked, Op.lockIllegal, Op.anyLocked,
    Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
  all_goals repeat' first | rfl | split | solve | simp_all

theorem copy_stack_effect (s : Cpu) {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) (h : stackChanging i = true) :
    (step i s).regs.rsp = s.regs.rsp ∨
    ((observe s i).write = some (s.regs.rsp - 8#64, 8) ∧ (step i s).regs.rsp = s.regs.rsp - 8#64) ∨
    ((observe s i).read = some (s.regs.rsp, 8) ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) ∨ StackAdjustment i := by
  simp only [Discv5.Copy.X86_64.instructions, Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes, Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals try { right; right; right; simp [StackAdjustment] }
  all_goals simp only [observe, step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setReg,
    Cpu.push, Cpu.popValue, Cpu.readMem, Cpu.writeMem, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView_q, Operand.locked, Op.lockIllegal, Op.anyLocked,
    Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
  all_goals repeat' first | rfl | split | solve | simp_all

theorem classified_stack_effect (s : Cpu) {i : Instr} (member : Classified i) (h : stackChanging i = true) :
    (step i s).regs.rsp = s.regs.rsp ∨
    ((observe s i).write = some (s.regs.rsp - 8#64, 8) ∧ (step i s).regs.rsp = s.regs.rsp - 8#64) ∨
    ((observe s i).read = some (s.regs.rsp, 8) ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) ∨ StackAdjustment i := by
  rcases member with own | find | equal | copy
  · exact own_stack_effect s own h
  · exact find_stack_effect s find h
  · exact equal_stack_effect s equal h
  · exact copy_stack_effect s copy h


def StackWindowEvent (high low : Address) (e : Access) : Prop :=
  (∀ p, e.write = some (p, 8) → p = low) ∧ e.read ≠ some (high, 8)

theorem ClassifiedReplay.stack_window {base stop high low : Address} {s t : Cpu} {events : List Access}
    (run : ClassifiedReplay base stop s events t) (clear : s.flags.df = false)
    (start : s.regs.rsp = high ∨ s.regs.rsp = low) (adjacent : low + 8#64 = high)
    (window : ∀ e ∈ events, StackWindowEvent high low e)
    (noAdjust : ∀ u prior i, Replay base stop s prior u → fetch base u = some i → ¬StackAdjustment i) :
    t.regs.rsp = high ∨ t.regs.rsp = low := by
  induction run with
  | done => exact start
  | @next u v i tail live away fetched classified rest ih =>
    have e := window _ (List.mem_cons_self ..)
    have noAdj := noAdjust u [] i (.done _) fetched
    have next : (step i u).regs.rsp = high ∨ (step i u).regs.rsp = low := by
      cases action : stackChanging i with
      | false =>
        have stable := classified_quiet_stack u live clear classified action
        rw [stable]; exact start
      | true =>
        rcases classified_stack_effect u classified action with same | ⟨write, value⟩ | ⟨read, value⟩ | adjust
        · rw [same]; exact start
        · exact Or.inr (value.trans (e.1 _ write))
        · rcases start with highSP | lowSP
          · exact (e.2 (by rw [← highSP]; exact read)).elim
          · exact Or.inl (by rw [value, lowSP, adjacent])
        · exact (noAdj adjust).elim
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      have same := congrArg (fun x => x.2.2.2.2.2.1) ambient
      exact same.trans clear
    have tailWindow : ∀ e ∈ tail, StackWindowEvent high low e := fun e member => window e (List.mem_cons_of_mem _ member)
    have later : ∀ v prior j, Replay base stop (step i u) prior v → fetch base v = some j → ¬StackAdjustment j := by
      intro v prior j path atPC
      apply noAdjust v (observe u i :: prior) j _ atPC
      exact .next live away fetched path
    exact ih nextClear next tailWindow later

end Discv5.SessionPut.X86_64
