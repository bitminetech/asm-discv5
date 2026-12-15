import Proofs.Discv5ShellReceiveMacOSArm64CallbackStack
import Proofs.Discv5ShellReceiveMacOSArm64LinkedAmbient
import Proofs.Discv5ShellReceiveMacOSArm64HandlerEdits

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


open Discv5.Bucket.ARM64 (read64_write64)
variable {q : Queue} {p : Address} {k : Loader}

structure CallbackSeparation (c : Context) (s : State) : Prop where
  head : ∀ a, Binding.LoaderByte (c.base-Linked.base) s.sp a → Apart a (c.process.thread+8) 8
  record : ∀ a, Binding.LoaderByte (c.base-Linked.base) s.sp a → Apart a (c.sp+248) 8

structure CallbackResult (c : Context) (s t : State) (q : Queue) : Prop where
  restored : Cleanup.Restored s t
  ambient : Ambient s t
  head : t.mem.read64 (c.process.thread+8) = q.handler.toBitVec
  previous : t.mem.read64 (c.sp+248) = q.previousHandler.toBitVec
  readable : t.mem.canRead (c.sp+248) 8 = true
  writable : t.mem.canWrite (c.process.thread+8) 8 = true
  removed : (unlinked c t.mem).read64 (c.process.thread+8) = q.previousHandler.toBitVec

theorem CallbackExit.result {cs : List Contract} (h : CallbackExit c s t q)
    (sep : CallbackSeparation c s) (stage : Stage watch (callbackContext c s.sp) s t l k n cs) :
    CallbackResult c (changeBytes l.writes s) (changeBytes k.writes t) q := by
  obtain ⟨_,_,_,steps⟩ := stage.path
  have ambient := binding_ambient steps.run
  have delta := loader_changes stage.loaded.support t.mem
  rw [edited_state,edited_state] at ambient ⊢
  have prior : (Binding.overlay k.writes t.mem).read64 (c.sp+248) = q.previousHandler.toBitVec :=
    (same_word fun i hi => delta.cells _ (fun z => sep.record _ z i hi rfl)).trans h.previous
  refine ⟨⟨h.restored.saved,h.restored.pc,h.restored.stack,h.restored.live⟩,ambient,
    ?_,prior,delta.readable _ _ h.readable,(delta.writable _ _).trans h.writable,?_⟩
  · exact (same_word fun i hi => delta.cells _ (fun z => sep.head _ z i hi rfl)).trans h.head
  · exact (read64_write64 ..).trans prior

end Timer

end Discv5.ShellReceive.MacOS.ARM64
