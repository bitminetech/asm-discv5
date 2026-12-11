import Proofs.Discv5ShellReceiveARM64LinuxEndpointRoute
import Requirements.Discv5ShellReceiveARM64LinuxNative

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

theorem confirm_cursor {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 36) (c : Completion) :
    ∃ trace, Replay s t trace [.clock c] (confirmDecide (afterConfirmClock c s t) deadline) ∧
      trace.length ≤ 21 ∧ Cursor s (confirmDecide (afterConfirmClock c s t) deadline) 40 ∧
      ConditionHolds .CS (confirmDecide (afterConfirmClock c s t) deadline).pstate =
        decide (deadline.toNat ≤ (observedClock c.reply).encoded.toNat) := by
  let next := afterConfirmClock c s t
  obtain ⟨first, clock, clockLen, stable, ⟨resumed, running, stack, saves⟩, now⟩ :=
    confirm_clock_call e start.frame start.running start.stack start.position c
  have at37 : next.pc = pcAt s.pc 37 := resumed
  have addr : next.readReg64 (.gpr 20) = (deadlineWord s).base :=
    (saves 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.deadlineAddr
  obtain ⟨last, cmp, cmpLen, at40, reached⟩ := confirm_compare e stable running addr at37
  have keep := Discv5.ShellNow.ARM64.Linux.terminal_frame c (confirmClockEntry s t)
  have buffer : Discv5.ShellNow.ARM64.Linux.buffer (confirmClockEntry s t) = (frame s).base := by
    change t.sp - 16#64 = s.sp - 240#64
    rw [start.stack]
    unfold localBase
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [buffer] at keep
  have saved : Saved s next := saved_clock start.saved keep.1
  have context : next.readReg64 (.gpr 19) = (context s).base :=
    (saves 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.contextAddr
  have target : next.readReg64 (.gpr 21) = (eventStorage s).base :=
    (saves 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.eventAddr
  refine ⟨_, clock.append cmp, ?_, ⟨stable, saved, running, stack.trans start.stack, context, addr, target, at40⟩, ?_⟩
  · simp only [List.length_append, cmpLen]
    omega
  · rw [reached, now, ← observed_clock_word]
    rfl

theorem confirmed_idle {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 40) (reached : ConditionHolds .CS t.pstate = true) :
    ∃ trace, Replay s t trace [] (confirmExpired s t) ∧
      trace.length = 1 ∧ Cursor s (confirmExpired s t) 76 := by
  obtain ⟨trace, steps, bound⟩ := confirm_expired e start.frame start.running start.position reached
  exact ⟨trace, steps, bound, ⟨start.frame, start.saved, start.running, start.stack,
    start.contextAddr, start.deadlineAddr, start.eventAddr, rfl⟩⟩

theorem confirmed_pending {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 40) (notReached : ConditionHolds .CS t.pstate = false) :
    ∃ trace, Replay s t trace [] (confirmUnarmed s t) ∧
      trace.length = 4 ∧ Cursor s (confirmUnarmed s t) 21 ∧
      (confirmUnarmed s t).readReg64 (.gpr 22) = 0 ∧ (confirmUnarmed s t).readReg64 .x2 = 0 := by
  obtain ⟨trace, steps, bound⟩ := confirm_unarmed e start.frame start.running start.position notReached
  exact ⟨trace, steps, bound, ⟨start.frame, start.saved, start.running, start.stack,
    start.contextAddr, start.deadlineAddr, start.eventAddr, rfl⟩, rfl, rfl⟩

end Discv5.ShellReceive.ARM64.Linux
