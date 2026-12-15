import Proofs.Discv5ShellReceiveMacOSArm64ErrorExitStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

open Discv5.ShellReceive (DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {due : Nat} {req : ReceiveRequest} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration samples.origin due}
    {poll : PairPollResult due samples.origin} {u : State} {start : StartTrace}


variable {errno : UInt32}

def Loader.registrationFailed (l : Loader) (c : Context) {origin due : Nat} (reg : Registration origin due) :=
  ((l.setup c).advance c Service.installTimer.image).afterFailure c reg

def registrationFailureChecks (c : Context) (old : CancelState) (q : Queue) (abi : TimerABI)
    (r : QueueOutput) {origin due : Nat} (reg : Registration origin due) (result : RegisterOutput reg) :=
  (setupChecks c old abi.setup r ++
    [expects (.common .armQueue) (timerRequest c (r.value.truncate 32)) c.sp
      (sitePC c.base 78) abi.install (fun dest reply => reply = registerReply c dest reg result)]) ++
    failureChecks c old q reg abi.lookup abi.release

theorem registration_failure_stage (e : TimerLoans s api exports p)
    (entry : Entry s u exports p samples due) (initial : StartRun s api exports samples start u)
    (layout : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg) (failed : Failure reg errno)
    (current : LoadedAt (context s exports p) u l) (area : LoadArea watch (context s exports p))
    (handler : HandlerArea watch (context s exports p)) (output : IdleArea watch (context s exports p)) :
    let c := context s exports p
    ∃ z, Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) (nativeIdle errno) ∧
      Stage watch c u z l (l.registrationFailed c reg) 173
        (registrationFailureChecks c old q abi r reg result) := by
  let c := context s exports p
  obtain ⟨thread,_⟩ := layout.keep entry.atWait
  have writable := ((wait_changes p entry.atWait).writable _ _).trans e.wait.frame
  obtain ⟨lead,t,run,n,state,first⟩ := setup_stage e.area entry.active entry.site entry.read
    writable thread old abi.setup r opened current area handler
  have setup : Setup s api exports p samples due old abi.setup r ⟨start,lead⟩ u t :=
    ⟨initial,entry,run,state⟩
  obtain ⟨mid,v,arm,k,active,spills,args,zero,dest,_,mem,second⟩ :=
    registration_stage e.area ⟨state.active,state.pc,state.access⟩
      (setup.read (canRead_slice _ _ 208 4 _ (by decide) frame))
      (setup.read (canRead_slice _ _ 128 8 _ (by decide) frame)) reg result abi.install first.loaded area
  have installed : RegistrationRun s api exports p samples due old abi.setup r reg result abi.install
      ⟨start,lead ++ mid⟩ u t v := ⟨⟨lead,mid,rfl,setup,arm⟩⟩
  have grant := installed.release e layout opened frame mem
  obtain ⟨_,z,_,_,restored,_,img,last⟩ :=
    error_exit_stage e.area active grant e.wait.event zero reg failed dest abi.lookup abi.release
      second.loaded area handler output
  have saved := saved_trans (saved_trans entry.atWait.saved state.saved) spills
  unfold registerCheck at second
  rw [state.descriptor] at second
  exact ⟨z,Now.restored_entry saved restored,img,(first.append second).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
