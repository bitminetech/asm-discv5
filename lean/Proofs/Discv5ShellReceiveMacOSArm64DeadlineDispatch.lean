import Proofs.Discv5ShellReceiveMacOSArm64FutureDispatch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (plan)
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus)

/-- A raw sample is requested exactly when both initial comparisons fall through. -/
def DecisionRun (base stop : Address) (exports : String → Address) (s : State)
    (params : ClockInputs) (scale clock : ABICompletion)
    (trace : List Observation) (out : State) : Prop :=
  ∃ mid front tail, trace = front ++ tail ∧ ScaleRun base stop exports s params scale front mid ∧
    if firstGuardTarget params (currentDeadline s) (s.readReg64 .x0) = 23 then
      FutureRun base stop exports mid clock tail out
    else tail = [] ∧ out = mid

theorem deadline_dispatch {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView} (params : ClockInputs) (scale clock : ABICompletion)
    (epoch : Nat) (sampled : clock.value.toNat = epoch % modulus)
    (start : s.pc = sitePC base 9) (live : s.status = .Running)
    (h : ScaleLoans base stop event exports process s) :
    ∃ t trace, DecisionRun base stop exports s params scale clock trace t ∧ trace.length ≤ 38 ∧
      WaitTarget base t (plan params.scale (currentDeadline s).toNat (s.readReg64 .x0).toNat epoch) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ ErrorLoans base stop exports process s.sp event t.mem ∧
      Kept s t ∧ t.mem = scaleMemory s params := by
  obtain ⟨v,front,native,n,site,active,stack,frame,now,due,den,num,args,stores,read⟩ :=
    scale_run params scale start live h
  let deadline := currentDeadline s
  let sample := s.readReg64 .x0
  rw [← deadline_plan params _ _ clock.value epoch sampled]
  by_cases later : firstGuardTarget params deadline sample = 23
  · rw [later] at site
    have aligned : v.spAligned = true := by unfold State.spAligned; rw [stack]; exact h.aligned
    have low : v.mem.canRead (v.sp + 216) 4 = true := by rw [stack]; exact read _ _ h.low
    have high : v.mem.canRead (v.sp + 220) 4 = true := by rw [stack]; exact read _ _ h.high
    obtain ⟨t,tail,run,m,goal,done,memory,sp,kept⟩ :=
      future_dispatch params clock deadline sample frame.idle.image active site frame.idle.outside
        frame.imports h.slide aligned low high (by rw [stack]; exact num) (by rw [stack]; exact den)
        now due
    refine ⟨t, front ++ tail, ⟨v,front,tail,rfl,native,?_⟩, ?_, ?_,done,sp.trans stack,?_,args.trans kept,memory.trans stores⟩
    · rw [if_pos later]; exact run
    · rw [List.length_append]; omega
    · rw [future_plan params deadline sample clock.value later]; exact goal
    · rw [memory]; exact frame
  · refine ⟨v, front ++ [], ⟨v,front,[],rfl,native,?_⟩, ?_, ?_,active,stack,frame,args,stores⟩
    · rw [if_neg later]; exact ⟨rfl,rfl⟩
    · rw [List.append_nil]; omega
    · change WaitTarget base v (deadlinePlan params deadline sample clock.value)
      change v.pc = sitePC base (firstGuardTarget params deadline sample) at site
      by_cases beyond : params.high.toNat < deadline.toNat
      · rw [deadlinePlan, if_pos beyond]
        simpa only [firstGuardTarget, if_pos beyond, WaitTarget] using site
      · by_cases past : deadline.toNat ≤ sample.toNat
        · rw [deadlinePlan, if_neg beyond, if_pos past]
          simpa only [firstGuardTarget, if_neg beyond, if_pos past, WaitTarget] using site
        · exact False.elim (later (by simp [firstGuardTarget, beyond, past]))

end Discv5.ShellReceive.MacOS.ARM64
