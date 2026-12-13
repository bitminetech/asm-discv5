import Proofs.Discv5ShellReceiveARM64WindowsPoll

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The wrapper is suspended at WSAPoll with its entire loan live. The
pending run stops before any poll result or error has been supplied. -/
def PendingPoll (api : APIs) (owner s : State)
    (socket : Socket) (milliseconds : Nat) : Prop :=
  s.status = .Running ∧ s.pc = api.poll ∧ s.sp = localBase owner ∧
    resume s = atSlot owner.pc 24 ∧ (pollCall s).arguments socket milliseconds ∧ pollLoan owner s

theorem Replay.before_poll {api owner socket s out old final trace args completion registers rest}
    (run : Replay api owner socket s old trace (.poll args completion registers :: rest) out final) :
    ∃ pending before ms, Replay api owner socket s old before [] pending none ∧
      before.length < trace.length ∧ pollCall pending = args ∧ PendingPoll api owner pending socket ms := by
  generalize receipts : Effect.poll args completion registers :: rest = effects at run
  induction run with
  | done => cases receipts
  | instruction instr running inside site fetched encoded loan tail ih =>
      obtain ⟨pending, before, ms, replay, bound, same, waiting⟩ := ih receipts
      exact ⟨pending, _, ms, .instruction instr running inside site fetched encoded loan replay,
        by simp only [List.length_cons]; omega, same, waiting⟩
  | endpoint atEndpoint link entry source target child tail ih =>
      obtain ⟨pending, before, ms, replay, bound, same, waiting⟩ := ih receipts
      exact ⟨pending, _, ms, .endpoint atEndpoint link entry source target child replay,
        by simp only [List.length_append]; omega, same, waiting⟩
  | poll registers completion running atAPI link frame arguments loan tail ih =>
      cases receipts
      exact ⟨_, [], _, .done _ _, by simp, rfl, running, atAPI, frame, link, arguments, loan⟩
  | clock | receive | lastError => cases receipts

theorem pending_poll {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first : Completion) :
    ∃ pending trace,
      Replay api owner socket owner none trace [.clock first] pending none ∧
      trace.length ≤ 50 ∧ PendingPoll api owner pending socket (firstInterval deadline first) := by
  obtain ⟨setup, _, initial, initLen, frame, saved, live, sp, pc, src, _, _, interval, _⟩ :=
    reaches_poll_setup entry first
  obtain ⟨out, _, args, suffix, arguments, suffixLen, _⟩ :=
    poll_native_return entry frame live sp src pc (firstInterval deadline first) interval
      (WindowsWait.interval_fits _ _) first .timedOut saved
  obtain ⟨waiting, before, ms, head, smaller, same, running, atAPI, stackPtr, link, waitingArgs, loan⟩ :=
    suffix.before_poll
  have actual : ms = firstInterval deadline first := by
    rw [same] at waitingArgs
    exact waitingArgs.2.1.symm.trans arguments.2.1
  subst ms
  exact ⟨waiting, _, initial.append head, by simp only [List.length_append]; omega,
    running, atAPI, stackPtr, link, waitingArgs, loan⟩

end Discv5.ShellReceive.ARM64.Windows
