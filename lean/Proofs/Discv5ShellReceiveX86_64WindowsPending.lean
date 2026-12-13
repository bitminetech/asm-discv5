import Proofs.Discv5ShellReceiveX86_64WindowsPoll

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The wrapper is suspended at WSAPoll with its entire loan live. The
pending run stops before any poll result or error has been supplied. -/
def PendingPoll (g : Discv5.ShellNow.X86_64.Windows.Grants) (api : APIs) (owner s : Cpu)
    (socket : Socket) (milliseconds : Nat) : Prop :=
  s.ms = none ∧ s.rip = api.poll ∧ s.regs.rsp = localBase owner - 8 ∧
    resume s = owner.rip + 0x65 ∧ (pollCall s).arguments socket milliseconds ∧ pollLoan g owner s

theorem Replay.before_poll {g api owner socket s out old final trace args completion registers rest}
    (run : Replay g api owner socket s old trace (.poll args completion registers :: rest) out final) :
    ∃ pending before ms, Replay g api owner socket s old before [] pending none ∧
      before.length < trace.length ∧ pollCall pending = args ∧ PendingPoll g api owner pending socket ms := by
  generalize receipts : Effect.poll args completion registers :: rest = effects at run
  induction run with
  | done => cases receipts
  | instruction site instr running inside pc bytes decoded loan tail ih =>
      obtain ⟨pending, before, ms, replay, bound, same, waiting⟩ := ih receipts
      exact ⟨pending, _, ms, .instruction site instr running inside pc bytes decoded loan replay,
        by simp only [List.length_cons]; omega, same, waiting⟩
  | endpoint atEndpoint link frame entry source target child tail ih =>
      obtain ⟨pending, before, ms, replay, bound, same, waiting⟩ := ih receipts
      exact ⟨pending, _, ms, .endpoint atEndpoint link frame entry source target child replay,
        by simp only [List.length_append]; omega, same, waiting⟩
  | poll registers completion running atAPI link frame arguments loan tail ih =>
      cases receipts
      exact ⟨_, [], _, .done _ _, by simp, rfl, running, atAPI, frame, link, arguments, loan⟩
  | clock | receive | lastError => cases receipts

theorem pending_poll {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first : Completion) :
    ∃ pending trace,
      Replay g api owner socket owner none trace [.clock first] pending none ∧
      trace.length ≤ 42 ∧ PendingPoll g api owner pending socket (firstInterval deadline first) := by
  obtain ⟨setup, _, initial, initLen, frame, saved, live, sp, pc, src, _, _, interval, _, _⟩ :=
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

end Discv5.ShellReceive.X86_64.Windows
