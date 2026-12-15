import Proofs.Discv5ShellReceiveMacOSArm64ReturnSite

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


structure CancelDetached (i : Input) (q : Queue) : Prop where
  pop : Ownership i.old ⟨.disabledForClose q,reserve i.table q,.disabled,q.handler⟩
    ⟨.handlerRemoved q,reserve i.table q,.disabled,q.previousHandler⟩
  close : Ownership i.old ⟨.handlerRemoved q,reserve i.table q,.disabled,q.previousHandler⟩
    ⟨.detached q,i.table,.disabled,q.previousHandler⟩
  cancel : Ownership i.old ⟨.detached q,i.table,.disabled,q.previousHandler⟩
    ⟨.cancelled,i.table,.enabled,q.previousHandler⟩
  removed : i.table q.fd = none

theorem cancel_detached {q : Queue} (enabled : i.old = .enabled) (fresh : Fresh i.table q)
    (d : Detached i.old i.table q) : CancelDetached i q :=
  ⟨d.pop,d.close,.cancelAfterDetach _ _ enabled (by rw [fresh.free];simp),fresh.free⟩

def ResponseData.cancellation : Response i samples → Prop
  | .single .. => False
  | .noQueue .. =>
    let head := UInt64.ofBitVec (i.s.mem.read64 (i.process.thread+8))
    Ownership i.old ⟨.disabledForAcquire,i.table,.disabled,head⟩
      ⟨.cancelled,i.table,.enabled,head⟩
  | .registration _ _ q .. => CancelDetached i q.queue
  | .pair _ _ r .. => CancelDetached i r.queue
  | .noSet _ _ r .. => CancelDetached i r.queue
  | .selected _ _ r a .. => CancelDetached i r.queue ∧ a.Restored

theorem restore_resources (mode : samples.wait i.s = .timer due)
    (enabled : i.old = .enabled) (r : Response i samples) (res : r.resources) : r.cancellation := by
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue _ _ _ output failed =>
    exact Ownership.cancelAfterAllocationFailure _ _ output.errno enabled failed.2
  | registration _ _ q =>
    obtain ⟨_,_,_,d⟩ := res
    exact cancel_detached enabled q.fresh d
  | pair _ _ r =>
    change Closed i r.queue _ at res
    exact cancel_detached enabled r.fresh res.released.closed
  | noSet _ _ r =>
    change Closed i r.queue _ at res
    exact cancel_detached enabled r.fresh res.released.closed
  | selected _ _ r a =>
    change Closed i r.queue _ ∧ a.Restored at res
    exact ⟨cancel_detached enabled r.fresh res.1.released.closed,res.2⟩

/-- The prefix ends at the last state-restoration call. The event and
ordinary return in the extension are not attributed to the canceled call. -/
theorem canceled_at_restore (g : Grants i) (mode : samples.wait i.s = .timer due)
    (enabled : i.old = .enabled) (r : Response i samples) :
    ∃ tr t, r.run tr t ∧ RestoreSite (context i.s i.exports i.process) i.old tr.timed ∧
      tr.length ≤ 318 ∧ r.cancellation ∧ Owns i.table i.req.socket := by
  obtain ⟨tr,t,_,path,_,final,res⟩ := completed g r
  exact ⟨tr,t,path,timed_restore mode r path,final.bound,restore_resources mode enabled r res,g.socket⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
