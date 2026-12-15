import Proofs.Discv5ShellReceiveMacOSArm64Opening
import Proofs.Discv5ShellReceiveMacOSArm64Measured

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

variable {s t u : State} {api : Address} {exports : String → Address}
    {samples : ClockSamples} {actions : List Action} {process : ProcessView}

variable {tr more : Trace}

namespace Exchange

variable {i : Input}


def Inspected (i : Input) (samples : ClockSamples) (tr : Trace) (t : State) (limit : Nat) :=
  Measured i.s i.exports i.api samples tr t limit ∧
    ∀ actions, Execution i.s i.exports i.api samples tr actions t →
      Opening i.s i.exports i.api samples tr actions t

theorem inspect (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    {limit : Nat} (m : Measured i.s i.exports i.api samples tr t limit)
    (last : ExternalPC i.s.pc t.pc) : Inspected i samples tr t limit :=
  ⟨m,fun _ h => h.opening g.entry.wait layout last⟩

theorem completed_opening (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr)) (r : Response i samples) :
    ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i samples tr v event ∧
      r.resources ∧ ReturnABI i.s v ∧ StartSafe i.s i.api tr.start v ∧
      Inspected i samples tr v 318 := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,safe,m⟩ := completed_replay g layout outside r
  exact ⟨tr,v,event,path,finish,final,res,abi,safe,inspect g layout m (by rw [abi.pc]; exact outside)⟩

theorem paused_opening (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (p : Pause i samples) :
    ∃ tr v, p.path tr v ∧ Inspected i samples tr v 240 ∧ p.ownership v ∧
      StartSafe i.s i.api tr.start v := by
  obtain ⟨tr,v,path,m,rest⟩ := paused_replay g layout p
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,inspect g layout m (by rw [pc]; exact layout op),rest⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
