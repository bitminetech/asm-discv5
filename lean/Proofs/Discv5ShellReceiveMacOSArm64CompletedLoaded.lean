import Proofs.Discv5ShellReceiveMacOSArm64Deliver
import Proofs.Discv5ShellReceiveMacOSArm64RestoreArrival
import Proofs.Discv5ShellReceiveMacOSArm64Measured
import Proofs.Discv5ShellReceiveMacOSArm64RestoreCancelExit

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

/-- The same native response determines the reference event, ownership,
ABI and loader-aware execution. If the last restoration instead cancels
the thread, only the prefix through export entry is taken. -/
def ResponseChecked (watch : Address → Prop) (r : Response i samples) (l : Loader) :=
  ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i samples tr v event ∧
    r.resources ∧ ReturnABI i.s v ∧ StartSafe i.s i.api tr.start v ∧
    Measured i.s i.exports i.api samples tr v 318 ∧ Delivered watch r l tr event ∧
    (∀ due, samples.wait i.s = .timer due → i.old = .enabled →
      RestoreArrival watch r l tr ∧ r.cancellation)

theorem completed_loaded (g : Grants i) (load : LoadGrants watch i l)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr))
    (r : Response i samples) (heap : r.space watch) : ResponseChecked watch r l := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,safe,measured⟩ :=
    completed_replay g load.layout outside r
  obtain ⟨_,run,_⟩ := measured.2
  obtain ⟨actual,reply,done⟩ := deliver g load run (by rw [abi.pc];exact outside) r heap
  rw [finish] at reply
  cases reply
  exact ⟨tr,v,event,path,finish,final,res,abi,safe,measured,done,
    fun _ mode enabled => ⟨done.restore load mode,restore_resources mode enabled r res⟩⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
