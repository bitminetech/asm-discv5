import Proofs.Discv5ShellReceiveMacOSArm64EnableBitmap

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


/-- The disabled region ends in a real call to pthread_setcancelstate.
The recorded prefix ends at the platform entry before any return is used. -/
def RestoreSite (c : Context) (old : CancelState) (tr : List Observation) :=
  ∃ front path stub tail s,
    tr = front ++ path ++ [observe (invocationInstruction Service.restore.image) (restoreArgs s)] ++
      stub ++ tail ∧
    Segment c.base c.stop s path (restoreArgs s) ∧
    Service.Call Service.restore c.base c.stop c.exports (restoreArgs s) stub ∧
    (Service.platform Service.restore c.base c.exports (restoreArgs s)).status = .Running ∧
    request (.common .cancellationState)
      (Service.platform Service.restore c.base c.exports (restoreArgs s)) =
      .common (.cancelState (cancelWord old) 0)

variable {trace : List Observation} {release : ReleaseABI} {free : FreeABI}

theorem RestoreSite.prepend (site : RestoreSite c old trace) (xs : List Observation) :
    RestoreSite c old (xs ++ trace) := by
  obtain ⟨a,b,d,e,v,rfl,rest⟩ := site
  exact ⟨xs ++ a,b,d,e,v,by simp only [List.append_assoc],rest⟩

theorem RestoreSite.append (site : RestoreSite c old trace) (xs : List Observation) :
    RestoreSite c old (trace ++ xs) := by
  obtain ⟨a,b,d,e,v,rfl,rest⟩ := site
  exact ⟨a,b,d,e ++ xs,v,by simp only [List.append_assoc],rest⟩

theorem live_of_segment {instruction : Observation} {rest : List Observation}
    {base stop : Address} (h : Segment base stop s (instruction :: rest) t) :
    s.status = .Running := by
  cases h with
  | step _ running _ _ _ _ _ => exact running

theorem RestoreRun.site {choice : ABICompletion} (run : RestoreRun c s old choice trace t) :
    RestoreSite c old trace := by
  obtain ⟨path,stub,rfl,steps,call⟩ := run
  have live : (restoreArgs s).status = .Running := live_of_segment call.run.transfer
  exact ⟨[],path,stub,[],s,by simp,steps,call.run,live,call.args⟩

theorem DisabledRelease.site (run : DisabledRelease c s old q release trace t) :
    RestoreSite c old trace := by
  obtain ⟨p,k,a,w,rfl,_,_,_,_,exit⟩ := run
  exact exit.site.prepend _

theorem ReleaseRun.site (run : ReleaseRun c s old q release trace t) :
    RestoreSite c old trace := by
  obtain ⟨front,tail,v,rfl,_,last⟩ := run
  exact last.site.prepend _

theorem HeapRelease.site (run : HeapRelease c s old q p free release trace t) :
    RestoreSite c old trace := by
  obtain ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,last⟩ := run
  exact last.site.prepend _

theorem ReleaseIdle.site (run : ReleaseIdle c s old q release trace t) :
    RestoreSite c old trace := by
  obtain ⟨_,_,_,rfl,close,_⟩ := run
  exact close.site.append _

theorem ReleasedIdle.site (run : ReleasedIdle c s old q p free release trace t) :
    RestoreSite c old trace := by
  obtain ⟨_,_,_,rfl,close,_⟩ := run
  exact close.site.append _

theorem ToDatagram.site (run : ToDatagram c s old q release trace t) :
    RestoreSite c old trace := by
  obtain ⟨_,_,rfl,close,_⟩ := run
  exact close.site.append _

theorem HeapToDatagram.site (run : HeapToDatagram c s old q p free release trace t) :
    RestoreSite c old trace := by
  obtain ⟨_,_,rfl,close,_⟩ := run
  exact close.site.append _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
