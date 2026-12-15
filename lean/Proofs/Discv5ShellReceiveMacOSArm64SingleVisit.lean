import Proofs.Discv5ShellReceiveMacOSArm64SingleSetupStage
import Proofs.Discv5ShellReceiveMacOSArm64DatagramLoad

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

def singleReply (c : Context) (out : PollOutput) (m : Memory) : ServiceReturn :=
  ⟨out.value,(m.write16 (c.sp+206) out.flags).write32 c.process.errnoAddress out.errno⟩

def singleCheck (c : Context) (fd : BitVec 32) (mode : WaitPlan) (abi : ABICompletion) (out : PollOutput) :=
  expects (.common .poll) (pollRequest c.sp mode) c.sp (sitePC c.base 176) abi
    (fun dest reply => pollRecord c fd dest.mem ∧ reply = singleReply c out dest.mem)

theorem record_edited {fd : BitVec 32} {edits : ByteEdits} (area : LoadArea watch c)
    (supported : Binding.Supported (c.base-Linked.base) c.sp edits) (h : pollRecord c fd s.mem) :
    pollRecord c fd (Binding.overlay edits s.mem) := by
  rw [← Binding.edited_memory]
  have kept (off : Nat) (fit : off+4 ≤ 272) :
      (changeBytes edits s).mem.read32 (c.sp+BitVec.ofNat 64 off) =
        s.mem.read32 (c.sp+BitVec.ofNat 64 off) :=
    Discv5.ENREndpoint.ARM64.read32_same _ fun i hi =>
      supported.outside s (fun m => ((area.data _ (.inl m)).1.subspan off 4 fit) i hi rfl)
  exact ⟨(kept 200 (by decide)).trans h.1,(kept 204 (by decide)).trans h.2⟩

theorem single_visit {fd : BitVec 32} (h : Active c s) (pc : s.pc = sitePC c.base 175)
    (args : request (.common .poll) s = pollRequest c.sp mode) (data : pollRecord c fd s.mem)
    (current : LoadedAt c s l) (area : LoadArea watch c) (abi : ABICompletion) (out : PollOutput) :
    Stage watch c s (resume (atPoll c.base c.exports s) abi (singleReply c out s.mem)) l
      (l.advance c pollImport) 12 [singleCheck c fd mode abi out] := by
  obtain ⟨_,v,_,call,_⟩ := invoke singleSite h pc _ args abi (singleReply c out s.mem)
  have half := (CopyMap.identity (watch := watch) c).half 206 out.flags (by decide)
  have delta : Changes (localWrite c) s.mem (singleReply c out s.mem).memory :=
    (half.frame s.mem).word _ (fun j hj => .inr ⟨j,hj,rfl⟩)
  have visit : Visit watch c singleSite s (pollRequest c.sp mode) abi (singleReply c out s.mem) v l
      (fun dest reply => pollRecord c fd dest.mem ∧ reply = singleReply c out dest.mem) := by
    apply call.visit h current area delta
    intro writes support dest mem
    rw [mem]
    refine ⟨record_edited area support data,?_⟩
    have permute := Binding.overlay_dword writes c.process.errnoAddress out.errno
      (s.mem.write16 (c.sp+206) out.flags) (fun w m => (area.data _ (.inl (support w m))).2)
    have inner : (Binding.overlay writes s.mem).write16 (c.sp+206) out.flags =
        Binding.overlay writes (s.mem.write16 (c.sp+206) out.flags) :=
      half.loader area writes support s.mem
    exact congrArg (ServiceReturn.mk out.value) ((congrArg
      (fun m : Memory => m.write32 c.process.errnoAddress out.errno) inner).trans permute).symm
  rw [call.finish] at visit
  exact visit.stage

end Timer

end Discv5.ShellReceive.MacOS.ARM64
