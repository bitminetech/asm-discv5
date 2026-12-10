import Proofs.Discv5SessionPutX86_64StackInstruction
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000

def StackAdjustment (i : Instr) : Prop :=
  (∃ v n, i = ⟨.bin .sub .q (.reg .rsp) (.imm v), n⟩) ∨
  (∃ v n, i = ⟨.bin .add .q (.reg .rsp) (.imm v), n⟩)

theorem own_changing_event (s : Cpu) {i : Instr} (member : i ∈ instructions) (h : stackChanging i = true) :
    (observe s i).write = some (s.regs.rsp - 8#64, 8) ∨
    (observe s i).read = some (s.regs.rsp, 8) ∨ StackAdjustment i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals simp [observe, StackAdjustment]

theorem find_changing_event (s : Cpu) {i : Instr} (member : i ∈ Discv5.SessionFind.X86_64.instructions) (h : stackChanging i = true) :
    (observe s i).write = some (s.regs.rsp - 8#64, 8) ∨
    (observe s i).read = some (s.regs.rsp, 8) ∨ StackAdjustment i := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals simp [observe, StackAdjustment]

theorem equal_changing_event (s : Cpu) {i : Instr} (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) (h : stackChanging i = true) :
    (observe s i).write = some (s.regs.rsp - 8#64, 8) ∨
    (observe s i).read = some (s.regs.rsp, 8) ∨ StackAdjustment i := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals simp [observe, StackAdjustment]

theorem copy_changing_event (s : Cpu) {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) (h : stackChanging i = true) :
    (observe s i).write = some (s.regs.rsp - 8#64, 8) ∨
    (observe s i).read = some (s.regs.rsp, 8) ∨ StackAdjustment i := by
  simp only [Discv5.Copy.X86_64.instructions, Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes, Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp only [stackChanging, Bool.false_eq_true] at h
  all_goals simp [observe, StackAdjustment]

theorem changing_has_stack_event (s : Cpu) (i : Instr) (member : Classified i) (h : stackChanging i = true) :
    (observe s i).write = some (s.regs.rsp - 8#64, 8) ∨
    (observe s i).read = some (s.regs.rsp, 8) ∨ StackAdjustment i := by
  rcases member with own | find | equal | copy
  · exact own_changing_event s own h
  · exact find_changing_event s find h
  · exact equal_changing_event s equal h
  · exact copy_changing_event s copy h

theorem classified_quiet_of_event (s : Cpu) {i : Instr} (live : s.ms = none) (clear : s.flags.df = false)
    (member : Classified i) (noWrite : (observe s i).write = none)
    (noRead : (observe s i).read ≠ some (s.regs.rsp, 8)) (noAdjust : ¬StackAdjustment i) :
    (step i s).regs.rsp = s.regs.rsp := by
  apply classified_quiet_stack s live clear member
  cases eq : stackChanging i with
  | false => rfl
  | true =>
    rcases changing_has_stack_event s i member eq with write | read | adjust
    · rw [noWrite] at write; contradiction
    · exact (noRead read).elim
    · exact (noAdjust adjust).elim

def StackQuietEvent (sp : Address) (e : Access) : Prop := e.write = none ∧ e.read ≠ some (sp, 8)

theorem ClassifiedReplay.quiet_stack {base stop : Address} {s t : Cpu} {events : List Access}
    (run : ClassifiedReplay base stop s events t) (clear : s.flags.df = false)
    (quiet : ∀ e ∈ events, StackQuietEvent s.regs.rsp e)
    (noAdjust : ∀ u prior i, Replay base stop s prior u → fetch base u = some i → ¬StackAdjustment i) :
    t.regs.rsp = s.regs.rsp := by
  induction run with
  | done => rfl
  | @next u v i tail live away fetched classified rest ih =>
    have e := quiet _ (List.mem_cons_self ..)
    have noAdj := noAdjust u [] i (.done _) fetched
    have delta := classified_quiet_of_event u live clear classified e.1 e.2 noAdj
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      have same := congrArg (fun x => x.2.2.2.2.2.1) ambient
      exact same.trans clear
    have tailQuiet : ∀ e ∈ tail, StackQuietEvent (step i u).regs.rsp e := by
      rw [delta]
      exact fun e member => quiet e (List.mem_cons_of_mem _ member)
    have later : ∀ v prior j, Replay base stop (step i u) prior v → fetch base v = some j → ¬StackAdjustment j := by
      intro v prior j path atPC
      apply noAdjust v (observe u i :: prior) j _ atPC
      exact .next live away fetched path
    exact (ih nextClear tailQuiet later).trans delta

end Discv5.SessionPut.X86_64
