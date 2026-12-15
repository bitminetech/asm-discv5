import Proofs.Discv5ShellReceiveMacOSX86DeadlineBranch

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOSWait (WaitPlan plan)
open Discv5.ShellNow.X86_64.MacOS (Grants Replay Granted Entry)

def waitPC (base : Val) : WaitPlan → Val
  | .infinite => base + 677
  | .immediate => base + 684
  | .timer _ => base + 63

def waitPlan (s : Cpu) (c : ClockReply) : WaitPlan :=
  plan intelScale (deadlineValue s).toNat (intelScale.sample c.value.toNat) c.value.toNat

structure Decision (s : Cpu) (exports : String → Val) (c : ClockReply) (t : Cpu) : Prop
    extends Context s exports t where
  unchanged : ∀ p : Val, Unmodified s p → t.mem.readSize .q p = s.mem.readSize .q p
  next : t.rip = waitPC s.rip (waitPlan s c)
  deadline : t.regs.rdx = deadlineValue s
  time : t.regs.rax = c.value / 1000000
  target : ∀ due, waitPlan s c = .timer due → (t.regs.rdx * 1000000).toNat = due

theorem wait_run {s u : Cpu} {exports : String → Val} {c : ClockReply}
    (post : ClockResult s exports c u) (outside : ReturnOutside s)
    (infinite : canonical (s.rip + 677) = true) (immediate : canonical (s.rip + 684) = true) :
    ∃ t trace, trace.length ≤ 6 ∧ Segment s.rip (continuation s) u trace t ∧ Decision s exports c t := by
  obtain ⟨before, n, load, start, pc, sample, deadline, max⟩ := deadline_inputs post outside
  let v := deadlineInputs u
  let w := afterHorizon s.rip v
  obtain ⟨first, k, guard, saved⟩ := guard_horizon start outside pc infinite
  have jump : w.rip = if maxMillisecond.toNat < (deadlineValue s).toNat
      then s.rip + 677 else s.rip + 54 := by
    change (if decide (v.regs.rcx.toNat < v.regs.rdx.toNat) then _ else _) = _
    simp only [show v.regs.rcx = _ from max, show v.regs.rdx = _ from deadline, decide_eq_true_eq]
  have same : waitPlan s c = deadlinePlan u.regs.rax (deadlineValue s) := post.decision.symm
  rw [deadlinePlan] at same
  by_cases large : maxMillisecond.toNat < (deadlineValue s).toNat
  · rw [if_pos large] at jump same
    refine ⟨w, _, ?_, load.append guard, saved, post.unchanged, ?_, deadline, sample.trans post.sample, ?_⟩
    · rw [List.length_append, n, k]; decide
    · rw [same]; exact jump
    · intro due eq; rw [same] at eq; contradiction
  rw [if_neg large] at jump same
  obtain ⟨last, m, step, held⟩ := guard_deadline saved outside jump immediate
  let t := afterDeadline s.rip w
  have dx : w.regs.rdx = deadlineValue s := deadline
  have ax : w.regs.rax = u.regs.rax := sample
  refine ⟨t, _, ?_, (load.append guard).append step, held, post.unchanged, ?_, dx, ax.trans post.sample, ?_⟩
  · rw [List.length_append, List.length_append, n, k, m]; decide
  · rw [same]
    change (if decide (w.regs.rdx.toNat ≤ w.regs.rax.toNat) then s.rip + 684 else s.rip + 63) = _
    rw [dx, ax]
    by_cases ready : (deadlineValue s).toNat ≤ u.regs.rax.toNat <;> simp [ready, waitPC]
  · intro due eq
    rw [same] at eq
    split at eq
    · contradiction
    · exact (congrArg (fun a : Val => (a * 1000000).toNat) dx).trans (WaitPlan.timer.inj eq)

def Clock.Returned (api stop : Val) (c : ClockReply) (s : Cpu)
    (body : List Discv5.ShellNow.X86_64.MacOS.Observation) (u : Cpu) :=
  Discv5.ShellNow.X86_64.MacOS.Replay api stop c s body u ∧ u.rip = stop

theorem entry_decision {s : Cpu} {exports : String → Val}
    (loans : EntryLoans s exports) (api : Val) (g : Grants) (c : ClockReply)
    (grant : Entry g api (clockChild s))
    (infinite : canonical (s.rip + 677) = true) (immediate : canonical (s.rip + 684) = true) :
    ∃ front body tail u t,
      Segment s.rip (continuation s) s front (clockChild s) ∧
      Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) body u ∧
      (∀ obs ∈ body, Granted g api (clockChild s) obs) ∧
      Segment s.rip (continuation s) u tail t ∧
      front.length + body.length + tail.length ≤ 26 ∧ Decision s exports c t := by
  obtain ⟨front, body, u, start, k, now, safe, m, post⟩ := clock_run loans api g c grant
  obtain ⟨t, tail, n, finish, dest⟩ := wait_run post loans.outside infinite immediate
  exact ⟨front, body, tail, u, t, start, ⟨now,post.next⟩, safe, finish, by omega, dest⟩

end Discv5.ShellReceive.MacOS.X86_64
