import Proofs.Discv5ShellReceiveMacOSSimulation
import Proofs.Discv5ShellReceiveMacOSArm64SafeImport
import Proofs.Discv5ShellReceiveMacOSArm64DispatchEdited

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

namespace Binding

variable {hidden : Address → Prop} {base stop : Address} {exports : String → Address}
    {binder : Address}

/-- Only private bytes in native reply memory may differ. The service,
arguments, link, ABI completion, result register, helpers and child calls
stay the same. -/
inductive PublicEvent (hidden : Address → Prop) : Event → Event → Prop
  | native {op arg sp link abi r edits} (ok : Confined hidden edits) :
      PublicEvent hidden (.inl (.native op arg sp link abi r))
        (.inl (.native op arg sp link abi (replyWith edits r)))
  | endpoint {sender event sp} : PublicEvent hidden (.inl (.endpoint sender event sp))
      (.inl (.endpoint sender event sp))
  | loader {pair} : PublicEvent hidden (.inr pair) (.inr pair)

theorem private_simulation (base stop binder : Address) (exports : String → Address) :
    Series.Simulation (LinkedStep base stop)
      (Series.combine (Perform base exports) (ResolveEvent base binder exports))
      hidden changeBytes (Timer.SafeAccess hidden) (Timer.SafeBoundary hidden base) (PublicEvent hidden) := by
  constructor
  · intro s xs t edits run guard input
    exact LinkedRun.changes run (fun w m o ho => guard o ho _ (input w m))
  intro s ev xs t edits other run allowed input pair
  cases pair with
  | @native op arg sp link abi r fresh ok =>
    change Perform base exports s (.native op arg sp link abi r) xs t at run
    cases run with
    | native pc =>
      refine ⟨fresh,ok,?_⟩
      have atExport : (changeBytes edits s).pc = exports op.symbol :=
        ByteEdits.preserve (put := patch) (P := fun v : State => v.pc = exports op.symbol)
          pc (fun _ h _ _ => h)
      have args := edited_arguments s edits
      rw [← resume_overlay]
      exact args.perform (op := op) atExport abi _
  | @endpoint sender event sp =>
    refine ⟨edits,input,?_⟩
    exact ByteEdits.both (put := patch)
      (P := fun u v => Perform base exports u (.endpoint sender event sp) xs v)
      run (fun _ _ h w m => Perform.commute h w.2 (allowed _ (input w m)))
  | @loader parcel =>
    refine ⟨edits,input,?_⟩
    exact ByteEdits.both (put := patch)
      (P := fun u v => ResolveEvent base binder exports u parcel xs v)
      run (fun _ _ h w m => ResolveEvent.commute h (allowed _ (input w m)) w.2)

end Binding

end Discv5.ShellReceive.MacOS.ARM64
