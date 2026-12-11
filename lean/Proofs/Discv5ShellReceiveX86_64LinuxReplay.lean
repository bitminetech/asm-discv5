import Models.Discv5ShellReceiveX86_64LinuxReplay
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.X86_64.Linux

open X86

theorem Replay.append {base stop originalSP : Val} {s t u : Cpu}
    {before after : List Observation} {first later : List Effect}
    (left : Replay base stop originalSP s before first t)
    (right : Replay base stop originalSP t after later u) :
    Replay base stop originalSP s (before ++ after) (first ++ later) u := by
  induction left with
  | done => exact right
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    exact .ordinary i instr live running pc bytes decoded retired (ih right)
  | clock completion pc running link stack completed tail ih =>
    rw [List.append_assoc]
    exact .clock completion pc running link stack completed (ih right)
  | endpoint pc running link stack completed tail ih =>
    rw [List.append_assoc]
    exact .endpoint pc running link stack completed (ih right)
  | poll completion live running pc bytes number tail ih =>
    exact .poll completion live running pc bytes number (ih right)
  | recv completion live running pc bytes number tail ih =>
    exact .recv completion live running pc bytes number (ih right)

/-- Prefixes include suspension between child instructions, and indicate whether
the clock's native transfer has already returned when the prefix stops. -/
inductive Prefix (s : Cpu) : Cpu → List Observation → List Effect → Prop where
  | caller {t trace effects} :
    Replay s.rip (continuation s) s.regs.rsp s trace effects t → Prefix s t trace effects
  | clock {start t trace effects childTrace} (completion : Discv5.ShellNow.X86_64.Linux.ClockCompletion) :
    Replay s.rip (continuation s) s.regs.rsp s trace effects start →
    start.rip = clockBase s.rip →
    ClockResume s.rip (Discv5.ShellNow.X86_64.Linux.continuation start) →
    start.regs.rsp = s.regs.rsp - 224 →
    Discv5.ShellNow.X86_64.Linux.Replay completion (clockBase s.rip) start.regs.rsp
      (Discv5.ShellNow.X86_64.Linux.continuation start) start childTrace t →
    Prefix s t (trace ++ childTrace.map .clock)
      (effects ++ if childTrace.any (fun obs => obs.call.isSome) then [.clock completion] else [])
  | endpoint {start t trace effects childTrace} :
    Replay s.rip (continuation s) s.regs.rsp s trace effects start →
    start.rip = endpointBase s.rip →
    Discv5.ShellEndpoint.X86_64.continuation start = endpointResume s.rip →
    start.regs.rsp = s.regs.rsp - 224 →
    Discv5.ShellEndpoint.X86_64.Segment .linux (endpointBase s.rip) (endpointResume s.rip) start childTrace t →
    Prefix s t (trace ++ childTrace.map .endpoint) effects

/-- At the event-writing sites Linux recvfrom has already bounded the
reported payload length by the requested capacity. Check the native rounding
and padding identities over that complete range inside the kernel. -/
theorem event_words (length : Val) (bounded : length ≤ 1280) :
    let rounded := (length + 63) &&& (-8)
    (length + 56 ≤ rounded) ∧ (rounded ≤ 1336) ∧
      (rounded - (length + 56) ≤ 7) ∧
      rounded - (length + 56) = (8 - length % 8) % 8 := by
  have allLengths : ∀ n : Fin 1281,
      let length : Val := BitVec.ofNat 64 n.val
      let rounded := (length + 63) &&& (-8)
      (length + 56 ≤ rounded) ∧ (rounded ≤ 1336) ∧
        (rounded - (length + 56) ≤ 7) ∧
        rounded - (length + 56) = (8 - length % 8) % 8 := by decide +kernel
  have fit : length.toNat < 1281 := Nat.lt_succ_of_le bounded
  simpa only [BitVec.ofNat_toNat] using allLengths ⟨length.toNat, fit⟩

end Discv5.ShellReceive.X86_64.Linux
