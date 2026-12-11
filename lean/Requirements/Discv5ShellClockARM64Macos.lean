import Models.Discv5ShellClockARM64MacosSpec

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline

def requirements : Requirements where
  image := image
  reference := ∀ clockAPI rngAPI c r s t trace, Entry clockAPI rngAPI s → Completed s clockAPI rngAPI c r t trace → Result s t c r
  abi := ∀ clockAPI rngAPI c r s t trace, Entry clockAPI rngAPI s → Completed s clockAPI rngAPI c r t trace →
    t.pc = continuation s ∧ t.sp = s.sp ∧ Restored s t ∧ ExtraSaved s t ∧ VectorSaved s t
  memorySafety := ∀ clockAPI rngAPI c r s t trace, Entry clockAPI rngAPI s → Completed s clockAPI rngAPI c r t trace →
    (∀ e ∈ trace.before ++ trace.after, AccessGranted s e) ∧
    (∃ a, Replay s.pc (continuation s) rngAPI (destination s) r s trace.before a ∧ a.pc = childBase s.pc ∧
      a.readReg64 .lr = sitePC s.pc 8 ∧ ∀ e ∈ trace.clock, Discv5.ShellNow.ARM64.System.Granted .macos clockAPI a e) ∧
    FramePreserved s t ∧ s.mem.canWrite (destination s + 8#64) 32 = true ∧
    (∀ a ∈ (expectedRandom s r).touched, (entropy s).Contains a)
  termination := ∀ clockAPI rngAPI c r s, Entry clockAPI rngAPI s → ∃ t trace, Completed s clockAPI rngAPI c r t trace ∧ trace.length ≤ 64 ∧
    (∀ u other, Completed s clockAPI rngAPI c r u other → t = u ∧ trace = other) ∧
    (∀ mid front, Replay s.pc (continuation s) rngAPI (destination s) r s front mid → front.length ≤ 8 ∧
      ∃ target rest, Replay s.pc (continuation s) rngAPI (destination s) r mid rest target ∧ target.pc = childBase s.pc ∧
        target.readReg64 .lr = sitePC s.pc 8) ∧
    (∀ a pre, Replay s.pc (continuation s) rngAPI (destination s) r s pre a → a.pc = childBase s.pc →
      (∀ mid events, ClockPrefix a.pc clockAPI (sitePC s.pc 8) c a events mid →
        events.length ≤ 25 ∧ ∃ final tail, Discv5.ShellNow.ARM64.System.Returned .macos a.pc clockAPI (sitePC s.pc 8) c mid tail final) ∧
      (∀ returned events, Discv5.ShellNow.ARM64.System.Returned .macos a.pc clockAPI (sitePC s.pc 8) c a events returned →
        ∀ mid front, Replay s.pc (continuation s) rngAPI (destination s) r returned front mid → front.length ≤ 24 ∧
          ∃ final tail, Replay s.pc (continuation s) rngAPI (destination s) r mid tail final ∧ final.pc = continuation s))
  concurrency := ∀ clockAPI rngAPI c r s t trace, Entry clockAPI rngAPI s → Completed s clockAPI rngAPI c r t trace → ∀ a b, Peer s a →
    ∃ after, Completed (patch s a b) clockAPI rngAPI c r after trace ∧ after.readReg64 .x0 = t.readReg64 .x0 ∧
      Restored t after ∧ ExtraSaved t after ∧ VectorSaved t after ∧ Result s after c r ∧
      ∀ p, ¬ Borrowed s p → after.mem.cells p = (patch t a b).mem.cells p
  publicTrace := ∀ clockAPI otherClock rngAPI otherRng c d r q s u t v trace other,
    Entry clockAPI rngAPI s → Entry otherClock otherRng u → PublicEq s u clockAPI otherClock rngAPI otherRng c d r q →
    Completed s clockAPI rngAPI c r t trace → Completed u otherClock otherRng d q v other → trace = other
  disclosure := ∀ clockAPI otherClock rngAPI otherRng c d r q s u t v trace other,
    Entry clockAPI rngAPI s → Entry otherClock otherRng u → PublicEq s u clockAPI otherClock rngAPI otherRng c d r q →
    Completed s clockAPI rngAPI c r t trace → Completed u otherClock otherRng d q v other → t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ cost childCost (divide : Address → Address → Nat) clockAPI otherClock rngAPI otherRng c d r q s u t v trace other,
    Entry clockAPI rngAPI s → Entry otherClock otherRng u → PublicEq s u clockAPI otherClock rngAPI otherRng c d r q →
    Completed s clockAPI rngAPI c r t trace → Completed u otherClock otherRng d q v other →
      modeledCost cost childCost trace = modeledCost cost childCost other ∧
      (c.value = d.value → modeledCost cost childCost trace + divide c.value 1000000 =
        modeledCost cost childCost other + divide d.value 1000000)
  effects := ∀ clockAPI rngAPI c r s t trace, Entry clockAPI rngAPI s → Completed s clockAPI rngAPI c r t trace →
    ambient t = ambient s ∧ (trace.before ++ trace.after).filterMap Observation.random =
      (if Discv5.ShellNow.ARM64.System.result .macos c.value = 0 then [] else [expectedRandom s r])
end Discv5.ShellClock.ARM64.Macos
