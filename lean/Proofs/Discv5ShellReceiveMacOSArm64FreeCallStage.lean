import Proofs.Discv5ShellReceiveMacOSArm64NestedDispatch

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


open Cleanup (freeSite FreeABI)

def freeCheck (c : Context) (p : Address) (free : FreeABI) : Contract :=
  expects (.common .releaseSet) (.common (.release p)) (c.sp-16) (sitePC c.base 229) free.completion
    (fun dest reply => reply = free.reply c dest.mem)

theorem free_call_stage {free : FreeABI} {p : Address}
    (h : Invocation c freeSite s (.common (.release p)) free.completion (free.reply c s.mem) tr t)
    (e : Cleanup.Entry c s) (stack : s.sp = c.sp-16) (aligned : s.spAligned = true)
    (load : LoadedAt c s l) (a : LoadArea c) (room : NestedArea c) (write : NestedWrite c s.mem) :
    Stage c s t (l.trimmed c) (l.nested c freeSite.image) 12 [freeCheck c p free] := by
  have after : LoadedAt c t (l.nested c freeSite.image) := by
    apply (load.nested a room freeSite.member).frame a
    rw [h.finish]
    exact (Changes.refl _ s.mem).word free.errno (local_errno c)
  obtain ⟨front,_,args,mem,run⟩ := h.nested_physical e stack aligned load a room write
  refine ⟨rfl,after,_,_,?_,.call ?_ front ⟨args,_,rfl,?_⟩ run⟩
  · rw [List.length_cons,Binding.route_length]
    split <;> decide
  · unfold Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · dsimp only [FreeABI.reply]
    have support := after.support
    dsimp only [Loader.nested] at support
    rw [mem]
    dsimp only [Loader.trimmed]
    rw [Binding.overlay_dword _ _ _ _ (fun w m => (a.data _ (support w m)).2)]
    rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
