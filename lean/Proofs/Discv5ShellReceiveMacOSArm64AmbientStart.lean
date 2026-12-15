import Proofs.Discv5ShellReceiveMacOSArm64AmbientSegment
import Proofs.Discv5ShellReceiveMacOSArm64WaitStart

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

variable {s t u v : State} {base stop api : Address} {exports : String → Address}
    {tr : List Observation} {process : ProcessView}

open Now (childState)
open Discv5.ShellNow.ARM64.System (Returned Granted)
variable {params : ClockInputs} {abi clock : ABICompletion} {samples : ClockSamples}

theorem resume_ambient (s : State) (abi : ABICompletion) (reply : ServiceReturn) :
    Ambient s (resume s abi reply) := native_ambient _ _ _

theorem ScaleRun.ambient (h : ScaleRun base stop exports s params abi tr t) : Ambient s t := by
  obtain ⟨_,_,_,_,front,stub,_,_,tail,_⟩ := h
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  exact front.ambient.trans ((stub.ambient member).trans
    ((resume_ambient _ abi (timebaseReturn (timebaseArgs s).mem ((timebaseArgs s).sp + 216)
      params.numerator params.denominator)).trans tail.ambient))

theorem FutureRun.ambient (h : FutureRun base stop exports s abi tr t) : Ambient s t := by
  obtain ⟨_,_,_,front,stub,_,_,tail,_⟩ := h
  have member : continuousImport ∈ armImages := List.getElem_mem (by decide : 1 < armImages.length)
  exact front.ambient.trans ((stub.ambient member).trans ((native_ambient abi _ s.mem).trans tail.ambient))

theorem DecisionRun.ambient (h : DecisionRun base stop exports s params abi clock tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,scale,last⟩ := h
  split at last
  · exact scale.ambient.trans last.ambient
  · rw [last.2]
    exact scale.ambient

theorem clock_ambient {events : List Discv5.ShellNow.ARM64.System.Observation}
    (e : WaitLoans s api exports process)
    (run : Returned .macos (LocalCall.now.target s.pc) api (LocalCall.now.link s.pc)
      abi (childState s) events t) :
    Ambient (childState s) t ∧ ∀ obs ∈ events, Granted .macos api (childState s) obs := by
  have entry := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨_,_,_,pc,live,mapped⟩ :=
    save_segment e.ordinary.idle.image e.save (Discv5.Bucket.ARM64.sp_aligned e.clock.aligned)
      e.frame e.live e.ordinary.idle.outside
  obtain ⟨_,childPC,childLink,_⟩ := local_call .now s.pc (s.readReg64 .lr) (entryState s)
    pc live (pc ▸ e.ordinary.idle.outside LocalCall.now.slot) mapped
  change (childState s).pc = _ at childPC
  change (childState s).readReg64 .lr = _ at childLink
  rw [← childPC,← childLink] at run
  let checked := _root_.ARM64.MacOS.discv5_shell_now.equal
  have regs := checked.abi _ _ _ _ _ entry run
  have effect := checked.effects _ _ _ _ _ entry run
  have tls := congrArg State.tpidrEl0 effect.1
  refine ⟨⟨tls,regs.2.2.2.2,?_⟩,(checked.memorySafety _ _ _ _ _ entry run).1⟩
  intro r kept
  simp only [State.readReg64,regs.2.2.2.1 r (unspilled_range kept).1]

def StartSafe (s : State) (api : Address) (trace : StartTrace) (t : State) :=
  Ambient s t ∧ ∀ obs ∈ trace.clock, Granted .macos api (childState s) obs

theorem StartRun.safe {trace : StartTrace} (run : StartRun s api exports samples trace t)
    (e : WaitLoans s api exports process) : StartSafe s api trace t := by
  obtain ⟨_,front,now,last⟩ := run
  obtain ⟨a,grant⟩ := clock_ambient e now
  exact ⟨front.ambient.trans (a.trans last.ambient),grant⟩

theorem StartSafe.trans {trace : StartTrace} (h : StartSafe s api trace u) (last : Ambient u v) :
    StartSafe s api trace v := ⟨h.1.trans last,h.2⟩

end Discv5.ShellReceive.MacOS.ARM64
