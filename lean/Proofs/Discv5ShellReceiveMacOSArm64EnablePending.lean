import Proofs.Discv5ShellReceiveMacOSArm64SuspendedExchange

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


/-- The cancellation handoff uses the state at libpthread entry. An
ordinary return from the same call is used only to recover the unchanged
memory and stack at that earlier boundary. -/
theorem suspend_enable {c : Context} {s t : State} {slot : Nat}
    {site : Service.Site slot (.common .cancellationState)}
    {tr : List Observation} {old : CancelState} {abi : ABICompletion}
    (call : Invocation c site s (.common (.cancelState (cancelWord old) 0)) abi
      (restoreReply c s) tr t) (h : Active c t) :
    let v := Service.platform site c.base c.exports s
    Suspended c site s (.common (.cancelState (cancelWord old) 0))
      ([observe (invocationInstruction site.image) s] ++ tr) v ∧ v.mem = t.mem := by
  have status := h.live
  have stack := h.stack
  rw [call.finish] at status stack
  refine ⟨⟨call.start,⟨tr,rfl,call.run⟩,rfl,status,call.run.target,call.args,call.run.memory,
    stack,call.run.link⟩,?_⟩
  rw [call.finish]; exact call.run.memory

def BeforeTimer (q : OpenQueue i) (samples : ClockSamples) (tr : Trace) (v : State) :=
  let c := context i.s i.exports i.process
  ∃ a b d tail u w x, tr.timed = a ++ b ++ (d ++ tail) ∧
    StartRun i.s i.api i.exports samples tr.start u ∧
    AcquireRun c u i.old q.abi.setup.acquire q.opened a w ∧
    ThreadRun c w q.abi.setup.thread b x ∧
    Segment c.base c.stop x d (installComplete x) ∧
    Suspended c Service.enableTimer (installComplete x) (.common (.cancelState (cancelWord i.old) 0))
      tail v

theorem before_timer (g : Grants i) (mode : samples.wait i.s = .timer due)
    (q : OpenQueue i) :
    ∃ tr v, BeforeTimer q samples tr v ∧ tr.length ≤ 97 ∧
      OwnsQueue i.old i.table q.queue ∧ Protected i q.queue 0 v ∧ NoBitmap i q.queue ∧
      (i.old = .enabled → Ownership i.old ⟨.callable q.queue,reserve i.table q.queue,i.old,q.queue.handler⟩
        ⟨.cancelled,i.table,.enabled,q.queue.previousHandler⟩) := by
  obtain ⟨tr,u,t,path,n,_,_,_,_,_,_,owned,retained⟩ :=
    to_timer g.entry mode q.layout q.fresh g.socket i.old q.abi.setup q.opened q.valid
  obtain ⟨a,b,d,w,x,split,acquire,thread,enable⟩ := path.timed
  obtain ⟨pre,stub,eq,install,call⟩ := enable
  obtain ⟨suspend,mem⟩ := suspend_enable call path.callable.active
  have grant := path.release q.layout q.valid g.frame
  have handler := grant.handler (path.record g.frame) q.layout.handler (path.read q.layout.area.readable)
  refine ⟨tr,_,⟨a,b,pre,_,u,w,x,?_,path.start,acquire,thread,install,suspend⟩,n,
    owned,⟨retained,?_,by simp [reserve]⟩,Lifetime.no_buffer i.old i.owners q.fresh g.socket,
    fun enabled => Lifetime.cancel_before_arm enabled q.fresh⟩
  · rw [split,eq]; simp only [List.append_assoc]
  · rw [mem]; exact handler.ready g.entry.area path.callable.active.slide grant.tls

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
