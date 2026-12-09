import Models.Discv5ShellClockX86_64LinuxSpec

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)

def Saved (s t : Cpu) : Prop :=
  ∀ reg : GPR, reg ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get reg = s.regs.get reg

def requirements : Requirements where
  image := image
  reference := ∀ g c r s t trace, Entry g s → Completed s c r t trace → Result s t c.reply r
  abi := ∀ g c r s t trace, Entry g s → Completed s c r t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Saved s t ∧ Ambient s t
  memorySafety := ∀ g c r s t trace, Entry g s → Completed s c r t trace →
    (∀ e ∈ trace.before ++ trace.after, Granted g s e) ∧
    (∃ a, Replay r s.rip (continuation s) (output s) s trace.before a ∧ a.rip = childBase s.rip ∧
      ∀ e ∈ trace.clock, Discv5.ShellNow.X86_64.Linux.Granted g a e) ∧
    (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧
    (∀ mid front, Replay r s.rip (continuation s) (output s) s front mid → ∀ e ∈ front, Granted g s e) ∧
    (∀ a pre, Replay r s.rip (continuation s) (output s) s pre a → a.rip = childBase s.rip →
      (∀ mid front, Discv5.ShellNow.X86_64.Linux.Replay c a.rip a.regs.rsp
        (Discv5.ShellNow.X86_64.Linux.continuation a) a front mid →
        ∀ e ∈ front, Discv5.ShellNow.X86_64.Linux.Granted g a e) ∧
      (∀ child events, Discv5.ShellNow.X86_64.Linux.Finished c a child events →
        ∀ mid front, Replay r s.rip (continuation s) (output s) child front mid → ∀ e ∈ front, Granted g s e))
  termination := ∀ g c r s, Entry g s → ∃ t trace, Completed s c r t trace ∧ trace.length ≤ 47 ∧
    (∀ u other, Completed s c r u other → t = u ∧ trace = other) ∧
    (∀ mid front, Replay r s.rip (continuation s) (output s) s front mid → front.length ≤ 10 ∧
      ∃ a rest, Replay r s.rip (continuation s) (output s) mid rest a ∧ a.rip = childBase s.rip) ∧
    (∀ a pre, Replay r s.rip (continuation s) (output s) s pre a → a.rip = childBase s.rip →
      (∀ mid front, Discv5.ShellNow.X86_64.Linux.Replay c a.rip a.regs.rsp
        (Discv5.ShellNow.X86_64.Linux.continuation a) a front mid → front.length ≤ 17 ∧
        ∃ last rest, Discv5.ShellNow.X86_64.Linux.Replay c a.rip a.regs.rsp
          (Discv5.ShellNow.X86_64.Linux.continuation a) mid rest last ∧
          last.rip = Discv5.ShellNow.X86_64.Linux.continuation a) ∧
      (∀ child events, Discv5.ShellNow.X86_64.Linux.Finished c a child events →
        ∀ mid front, Replay r s.rip (continuation s) (output s) child front mid → front.length ≤ 47 ∧
        ∃ last rest, Replay r s.rip (continuation s) (output s) mid rest last ∧ last.rip = continuation s))
  concurrency := ∀ g c r s t trace, Entry g s → Completed s c r t trace → ∀ a b, Peer s a →
    ∃ after, Completed (patch s a b) c r after trace ∧ after.regs.rax = t.regs.rax ∧
      Saved t after ∧ Ambient t after ∧ Result s after c.reply r ∧
      ∀ p, ¬(frame s.regs.rsp).Contains p → ¬(tick s).Contains p → after.mem.read p = (patch t a b).mem.read p
  publicTrace := ∀ g h c d r q s u t v trace other, Entry g s → Entry h u → PublicEq s u c d r q →
    Completed s c r t trace → Completed u d q v other → trace = other
  disclosure := ∀ g h c d r q s u t v trace other, Entry g s → Entry h u → PublicEq s u c d r q →
    Completed s c r t trace → Completed u d q v other → t.regs.rax = v.regs.rax
  timing := ∀ cost childCost mul div g h c d r q s u t v trace other,
    Entry g s → Entry h u → PublicEq s u c d r q → Completed s c r t trace → Completed u d q v other →
      modeledCost cost childCost mul div c trace = modeledCost cost childCost mul div d other
  effects := ∀ g c r s t trace, Entry g s → Completed s c r t trace → Ambient s t ∧
    (trace.before ++ trace.after).filterMap Observation.random =
      if Discv5.ShellNow.reference c.reply = 0#64 then [] else [expectedRandom s r]
end Discv5.ShellClock.X86_64.Linux
