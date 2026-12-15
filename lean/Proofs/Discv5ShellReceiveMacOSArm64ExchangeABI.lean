import Proofs.Discv5ShellReceiveMacOSArm64AmbientPause
import Proofs.Discv5ShellReceiveMacOSArm64RestoreCancelExit

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

namespace Timer

variable {origin due : Nat}

namespace Exchange

variable {i : Input} {samples : ClockSamples} {tr : Trace} {v : State}

theorem response_safe (e : WaitLoans i.s i.api i.exports i.process)
    (r : Response i samples) (h : r.run tr v) : StartSafe i.s i.api tr.start v := by
  cases r <;> simp only [ResponseData.run] at h
  case single => exact PollRun.safe h e
  case pair =>
    unfold PairPath at h
    split at h <;> exact h.safe e
  case selected _ _ _ _ selection _ _ =>
    cases selection <;> simp only [SelectPath] at h <;> exact h.safe e
  all_goals exact h.safe e

structure ReturnABI (s t : State) : Prop extends Now.ReturnedFrame s t where
  tls : t.tpidrEl0 = s.tpidrEl0
  vectors : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
    (t.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64
  preserved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 30 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem return_abi {s t : State} (frame : Now.ReturnedFrame s t) (a : Ambient s t) :
    ReturnABI s t := by
  refine ⟨frame, a.1, a.2.1, ?_⟩
  intro r lower upper
  by_cases kept : Unspilled r
  · exact a.2.2 _ kept
  have classify : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 30 →
      ¬(r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) →
      r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 29 := by decide +kernel
  have cases' := classify r lower upper kept
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frame.x19
  · exact frame.x20
  · exact frame.x21
  · exact frame.x22
  · exact frame.x23
  · exact frame.x24
  · exact frame.fp

theorem completed_abi (g : Grants i) (r : Response i samples) :
    ∃ trace t event, r.run trace t ∧ r.finish = .returned event ∧ Final i samples trace t event ∧
      r.resources ∧ ReturnABI i.s t ∧ StartSafe i.s i.api trace.start t := by
  obtain ⟨trace,t,event,run,finish,final,resources⟩ := completed g r
  have safe := response_safe g.entry.wait r run
  exact ⟨trace,t,event,run,finish,final,resources,return_abi final.frame safe.1,safe⟩

theorem paused_abi (g : Grants i) (pause : Pause i samples) :
    ∃ trace t, pause.path trace t ∧ trace.length ≤ 240 ∧ pause.ownership t ∧
      StartSafe i.s i.api trace.start t := by
  obtain ⟨trace,t,run,n,ownership⟩ := suspended g pause
  exact ⟨trace,t,run,n,ownership,pause_safe g.entry.wait pause run⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
