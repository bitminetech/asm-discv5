import Proofs.Discv5ShellReceiveMacOSSimulation
import Proofs.Discv5ShellReceiveMacOSX86SafeImport
import Proofs.Discv5ShellReceiveMacOSX86DispatchEdited

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

variable {hidden : Val → Prop}
    {binder : Val}

/-- Only private bytes in native reply memory may differ. The service,
arguments, link, ABI completion, result register, helpers and child calls
stay the same. -/
inductive PublicEvent (hidden : Val → Prop) : Event → Event → Prop
  | native {op arg sp link abi r edits} (ok : Confined hidden edits) :
      PublicEvent hidden (.inl (.native op arg sp link abi r))
        (.inl (.native op arg sp link abi (replyWith edits r)))
  | endpoint {sender event sp} : PublicEvent hidden (.inl (.endpoint sender event sp))
      (.inl (.endpoint sender event sp))
  | loader {pair} : PublicEvent hidden (.inr pair) (.inr pair)

theorem private_simulation (base stop binder : Val) (exports : String → Val) :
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
      have atExport : (changeBytes edits s).rip = exports op.symbol :=
        ByteEdits.preserve (put := patch) (P := fun v : Cpu => v.rip = exports op.symbol)
          pc (fun _ h _ _ => h)
      have args := edited_arguments (s := s) (op := op) (edits := edits)
        (fun w m => allowed _ (input w m))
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

end Discv5.ShellReceive.MacOS.X86_64
