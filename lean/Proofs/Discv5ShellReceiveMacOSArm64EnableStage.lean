import Proofs.Discv5ShellReceiveMacOSArm64InstallStage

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

def enableCheck (c : Context) (old : CancelState) (abi : ABICompletion) : Contract :=
  expects (.common .cancellationState) (.common (.cancelState (cancelWord old) 0))
    c.sp (sitePC c.base 60) abi (fun dest reply => reply = restoreReply c dest)

theorem EnableRun.stage {old : CancelState} (run : EnableRun c s old abi tr t)
    (h : Active c s) (a : Area c) (pc : s.pc = sitePC c.base 48)
    (pthread : Thread c s) (thread : s.readReg64 .x0 = c.process.thread)
    (saved : SavedMode c s old) (writable : s.mem.canWrite c.sp 272 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (ha : HandlerArea watch c) :
    Stage watch c s t l (l.advance c Service.enableTimer.image) 23 [enableCheck c old abi] := by
  obtain ⟨_,_,_,_,call⟩ := run
  obtain ⟨_,_,_,post⟩ := install_run h a pc pthread thread saved writable
  have lead := install_stage h a pc pthread thread saved writable current area ha
  have restore := Invocation.cancel_visit (old := .disabled) (ptr := 0)
    (mode := cancelWord old) call post.active lead.loaded area (.inl rfl)
  exact lead.append restore.stage

end Timer

end Discv5.ShellReceive.MacOS.ARM64
