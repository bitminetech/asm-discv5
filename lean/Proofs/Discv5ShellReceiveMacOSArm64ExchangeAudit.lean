import Proofs.Discv5ShellReceiveMacOSArm64PauseBoundaries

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

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

def CompleteAudit (r : Response i samples) (l : Loader) :=
  ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i samples tr v event ∧
    r.resources ∧ ReturnABI i.s v ∧ StartSafe i.s i.api tr.start v ∧
    Measured i.s i.exports i.api samples tr v 318 ∧ ReturnedLoaded i l samples tr event ∧
    Delivered r l tr event ∧
    (∀ due, samples.wait i.s = .timer due → i.old = .enabled →
      RestoreArrival r l tr ∧ r.cancellation ∧
        Reached i l samples tr (.common .cancellationState))

def PauseAudit (p : Pause i samples) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api samples tr v 240 ∧ p.ownership v ∧
    StartSafe i.s i.api tr.start v ∧
    p.arrival l tr ∧ p.reached l tr

theorem complete_audit (g : Grants i) (load : LoadGrants i l)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr))
    (r : Response i samples) (heap : r.heap) : CompleteAudit r l := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,safe,measured,done,cancel⟩ :=
    completed_loaded g load outside r heap
  refine ⟨tr,v,event,path,finish,final,res,abi,safe,measured,
    done.returned g load outside final.bound,done,?_⟩
  intro due mode enabled
  obtain ⟨arrival,release⟩ := cancel due mode enabled
  exact ⟨arrival,release,restore_boundary g load final.bound arrival⟩

theorem pause_audit (g : Grants i) (load : LoadGrants i l)
    (p : Pause i samples) (heap : p.heap) : PauseAudit p l := by
  obtain ⟨tr,v,path,measured,owner,safe,arrive⟩ := paused_loaded g load p heap
  exact ⟨tr,v,path,measured,owner,safe,arrive,
    pause_boundaries g load p (Nat.le_trans measured.1 (by decide)) arrive⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
