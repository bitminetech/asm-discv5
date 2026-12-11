import Models.Discv5ShellClockX86_64MacosSpec

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)

def requirements : Requirements where
  image := image ++ importImage
  reference := ∀ g clockAPI rngAPI c r s t trace, Entry g clockAPI rngAPI s →
    Completed s clockAPI rngAPI c r t trace → Result s t c r
  abi := ∀ g clockAPI rngAPI c r s t trace, Entry g clockAPI rngAPI s →
    Completed s clockAPI rngAPI c r t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Saved s t ∧ Ambient s t
  memorySafety := ∀ g clockAPI rngAPI c r s t trace, Entry g clockAPI rngAPI s →
    Completed s clockAPI rngAPI c r t trace →
    (∀ e ∈ trace.before ++ trace.after, Granted g rngAPI s e) ∧
    (∃ a, Replay r rngAPI s.rip (childBase s.rip) (output s) s trace.before a ∧ a.rip = childBase s.rip ∧
      ∀ e ∈ trace.clock, Discv5.ShellNow.X86_64.MacOS.Granted g clockAPI a e) ∧
    (∀ a, ¬(frame s.regs.rsp).Contains a → ¬(childFrame s.regs.rsp).Contains a →
      ¬(tick s).Contains a → t.mem.read a = s.mem.read a) ∧
    (∀ mid front, Replay r rngAPI s.rip (childBase s.rip) (output s) s front mid → ∀ e ∈ front, Granted g rngAPI s e) ∧
    (∀ a pre, Replay r rngAPI s.rip (childBase s.rip) (output s) s pre a → a.rip = childBase s.rip →
      (∀ mid front, Discv5.ShellNow.X86_64.MacOS.Replay clockAPI
        (Discv5.ShellNow.X86_64.MacOS.continuation a) c a front mid →
        ∀ e ∈ front, Discv5.ShellNow.X86_64.MacOS.Granted g clockAPI a e) ∧
      (∀ child events, Discv5.ShellNow.X86_64.MacOS.Finished clockAPI c a child events →
        ∀ mid front, Replay r rngAPI s.rip (continuation s) (output s) child front mid →
          ∀ e ∈ front, Granted g rngAPI s e))
  termination := ∀ g clockAPI rngAPI c r s, Entry g clockAPI rngAPI s →
    ∃ t trace, Completed s clockAPI rngAPI c r t trace ∧ trace.length ≤ 45 ∧
    (∀ u other, Completed s clockAPI rngAPI c r u other → t = u ∧ trace = other) ∧
    (∀ mid front, Replay r rngAPI s.rip (childBase s.rip) (output s) s front mid → front.length ≤ 10 ∧
      ∃ a rest, Replay r rngAPI s.rip (childBase s.rip) (output s) mid rest a ∧ a.rip = childBase s.rip) ∧
    (∀ a pre, Replay r rngAPI s.rip (childBase s.rip) (output s) s pre a → a.rip = childBase s.rip →
      (∀ mid front, Discv5.ShellNow.X86_64.MacOS.Replay clockAPI
        (Discv5.ShellNow.X86_64.MacOS.continuation a) c a front mid → front.length ≤ 9 ∧
        ∃ last rest, Discv5.ShellNow.X86_64.MacOS.Replay clockAPI
          (Discv5.ShellNow.X86_64.MacOS.continuation a) c mid rest last ∧
          last.rip = Discv5.ShellNow.X86_64.MacOS.continuation a) ∧
      (∀ child events, Discv5.ShellNow.X86_64.MacOS.Finished clockAPI c a child events →
        ∀ mid front, Replay r rngAPI s.rip (continuation s) (output s) child front mid → front.length ≤ 26 ∧
        ∃ last rest, Replay r rngAPI s.rip (continuation s) (output s) mid rest last ∧ last.rip = continuation s))
  concurrency := ∀ g clockAPI rngAPI c r s t trace, Entry g clockAPI rngAPI s →
    Completed s clockAPI rngAPI c r t trace → ∀ a b, Peer s a →
    ∃ after, Completed (patch s a b) clockAPI rngAPI c r after trace ∧ after.regs.rax = t.regs.rax ∧
      Saved t after ∧ Ambient t after ∧ Result s after c r ∧
      ∀ p, ¬(frame s.regs.rsp).Contains p → ¬(childFrame s.regs.rsp).Contains p →
        ¬(tick s).Contains p → after.mem.read p = (patch t a b).mem.read p
  publicTrace := ∀ g h ca ra cb rb c d r q s u t v trace other,
    Entry g ca ra s → Entry h cb rb u → PublicEq ca ra cb rb s u c d r q →
    Completed s ca ra c r t trace → Completed u cb rb d q v other → trace = other
  disclosure := ∀ g h ca ra cb rb c d r q s u t v trace other,
    Entry g ca ra s → Entry h cb rb u → PublicEq ca ra cb rb s u c d r q →
    Completed s ca ra c r t trace → Completed u cb rb d q v other → t.regs.rax = v.regs.rax
  timing := ∀ cost childCost (divide : Val → Val → Nat) g h ca ra cb rb c d r q s u t v trace other,
    Entry g ca ra s → Entry h cb rb u → PublicEq ca ra cb rb s u c d r q →
    Completed s ca ra c r t trace → Completed u cb rb d q v other →
      modeledCost cost childCost trace = modeledCost cost childCost other ∧
      (c.value = d.value → modeledCost cost childCost trace + divide c.value 1000000 =
        modeledCost cost childCost other + divide d.value 1000000)
  effects := ∀ g ca ra c r s t trace, Entry g ca ra s → Completed s ca ra c r t trace →
    Ambient s t ∧ (trace.before ++ trace.after).filterMap Observation.random =
      if clockResult c = 0 then [] else [expectedRandom s r]
end Discv5.ShellClock.X86_64.Macos
