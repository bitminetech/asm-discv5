import Requirements.Discv5ShellNowX86_64Windows

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

theorem Replay.append {api stop : Val} {c : Completion} {s t u : Cpu}
    {xs ys : List Observation} (a : Replay api stop c s xs t)
    (b : Replay api stop c t ys u) : Replay api stop c s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | instruction i live running outside fetched retired tail ih =>
    exact .instruction i live running outside fetched retired (ih b)
  | clock live atAPI running outputPtr tail ih =>
    exact .clock live atAPI running outputPtr (ih b)

theorem Completion.finish_rax (c : Completion) (s : Cpu) : (c.finish s).regs.rax = c.rax := by rfl

theorem Completion.finish_rsp (c : Completion) (s : Cpu) : (c.finish s).regs.rsp = s.regs.rsp + 8 := by rfl

theorem Completion.finish_rip (c : Completion) (s : Cpu) :
    (c.finish s).rip = s.mem.readSize .q s.regs.rsp := by rfl

theorem Completion.finish_live (c : Completion) (s : Cpu) : (c.finish s).ms = s.ms := by rfl

theorem Completion.finish_df (c : Completion) (s : Cpu) : (c.finish s).flags.df = s.flags.df := by rfl

end Discv5.ShellNow.X86_64.Windows
