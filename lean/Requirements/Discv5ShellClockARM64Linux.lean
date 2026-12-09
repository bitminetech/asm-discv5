import Models.Discv5ShellClockARM64LinuxSpec

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

def requirements : Requirements where
  image := image
  reference := ∀ c r s t trace, Entry s → Completed s c r t trace → Result s t c.reply r
  abi := ∀ c r s t trace, Entry s → Completed s c r t trace →
    t.pc = continuation s ∧ t.sp = s.sp ∧ Restored s t ∧ ExtraSaved s t ∧ t.vregs = s.vregs
  memorySafety := ∀ c r s t trace, Entry s → Completed s c r t trace →
    (∀ e ∈ trace.before ++ trace.after, AccessGranted s e) ∧
    (∃ a, Replay s.pc (continuation s) r s trace.before a ∧ a.pc = childBase s.pc ∧
      a.readReg64 .lr = sitePC s.pc 8 ∧ ∀ e ∈ trace.clock, Discv5.ShellNow.ARM64.Linux.Granted a e) ∧
    FramePreserved s t ∧
    s.mem.canWrite (destination s + 8#64) 32 = true ∧
    (∀ a ∈ (expectedRandom s r).touched, (entropy s).Contains a)
  termination := ∀ c r s, Entry s → ∃ t trace, Completed s c r t trace ∧ trace.length ≤ 41 ∧
    (∀ u other, Completed s c r u other → t = u ∧ trace = other) ∧
    (∀ mid front, Replay s.pc (continuation s) r s front mid → front.length ≤ 8 ∧
      ∃ target rest, Replay s.pc (continuation s) r mid rest target ∧ target.pc = childBase s.pc ∧
        target.readReg64 .lr = sitePC s.pc 8) ∧
    (∀ a pre, Replay s.pc (continuation s) r s pre a → a.pc = childBase s.pc →
      (∀ mid events, Discv5.ShellNow.ARM64.Linux.Prefix a.pc (sitePC s.pc 8) c a events mid →
        events.length ≤ 17 ∧ ∃ final tail, Discv5.ShellNow.ARM64.Linux.Returned a.pc (sitePC s.pc 8) c mid tail final) ∧
      (∀ returned events, Discv5.ShellNow.ARM64.Linux.Returned a.pc (sitePC s.pc 8) c a events returned →
        ∀ mid front, Replay s.pc (continuation s) r returned front mid → front.length ≤ 16 ∧
          ∃ final tail, Replay s.pc (continuation s) r mid tail final ∧ final.pc = continuation s))
  concurrency := ∀ c r s t trace, Entry s → Completed s c r t trace → ∀ a b, Peer s a →
    ∃ after, Completed (patch s a b) c r after trace ∧ after.readReg64 .x0 = t.readReg64 .x0 ∧
      Restored t after ∧ ExtraSaved t after ∧ after.vregs = t.vregs ∧ Result s after c.reply r ∧
      ∀ p, ¬ Borrowed s p → after.mem.cells p = (patch t a b).mem.cells p
  publicTrace := ∀ c d r q s u t v trace other, Entry s → Entry u → PublicEq s u c d r q →
    Completed s c r t trace → Completed u d q v other → trace = other
  disclosure := ∀ c d r q s u t v trace other, Entry s → Entry u → PublicEq s u c d r q →
    Completed s c r t trace → Completed u d q v other → t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ cost childCost mul div c d r q s u t v trace other, Entry s → Entry u → PublicEq s u c d r q →
    Completed s c r t trace → Completed u d q v other →
      modeledCost cost childCost mul div c trace = modeledCost cost childCost mul div d other
  effects := ∀ c r s t trace, Entry s → Completed s c r t trace → ambient t = ambient s ∧
    (trace.before ++ trace.after).filterMap Observation.random =
      if Discv5.ShellNow.reference c.reply = 0#64 then [] else [expectedRandom s r]

end Discv5.ShellClock.ARM64.Linux
