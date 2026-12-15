import Proofs.Discv5ShellReceiveMacOSArm64DropStage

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


variable {old : CancelState} {q : Queue}

def Loader.noSet (l : Loader) (c : Context) :=
  ((l.allocating c).advance c Service.allocationErrno.image).detached c

def noSetChecks (c : Context) (old : CancelState) (q : Queue) (choice : SetABI) (words : Nat)
    (err : UInt32) (get : ABICompletion) (abi : ReleaseABI) :=
  allocationChecks c old choice words
    (fun dest reply => reply = allocateSetReturn c.process dest.mem none (4*words) err) ++
    ([lookupCheck c 140 get] ++ detachChecks c old q abi)

theorem no_set_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (space : ReleaseSpace c s.mem old q) (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0) (first : s.mem.canRead (c.sp+200) 4 = true)
    (err : UInt32) (choice : SetABI) (get : ABICompletion) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c) :
    ∃ trace out, NoSet c s old q err choice get abi trace out ∧ trace.length = 58 ∧
      Reloaded s out ∧ EventImage out.mem c.event (nativeIdle err) ∧
      Stage watch c s out l (l.noSet c) 98 (noSetChecks c old q choice (countWords c s) err get abi) := by
  have delta : Changes (localWrite c) s.mem (allocFailure c s err).memory :=
    (Changes.refl _ _).word err.toBitVec (a := c.process.errnoAddress) (fun j hj => .inr ⟨j,hj,rfl⟩)
  obtain ⟨front,v,alloc,n,live,site,_,mem,_,_,count,_,lead⟩ :=
    allocate_stage h pc first space.close.queue old choice (allocFailure c s err) (h.loans.word a.errno err.toBitVec)
      current area area.keep delta
      (fun dest reply => reply = allocateSetReturn c.process dest.mem none (4*countWords c s) err)
      (by
        intro writes support dest mem
        change Binding.replyWith writes (allocFailure c s err) =
          ⟨0,dest.mem.write32 c.process.errnoAddress err.toBitVec⟩
        rw [mem,Binding.overlay_dword _ _ _ _ (fun w m => (area.data _ (.inl (support w m))).2)]
        rfl)
  have f : Changes (working c) s.mem v.mem := by
    rw [mem]
    exact (Changes.refl (working c) s.mem).word err.toBitVec (a := c.process.errnoAddress)
      (fun i hi => .inr (.inr ⟨i,hi,rfl⟩))
  have value : v.mem.read32 c.process.errnoAddress = err.toBitVec := by
    rw [mem]; exact read_errno_write _ _ _
  obtain ⟨tail,out,path,k,restored,image,last⟩ :=
    drop_disabled_stage a live site (space.preserve a f) safe (count.trans clear) err value get abi
      lead.loaded area handler output
  exact ⟨_,out,⟨front,v,tail,rfl,alloc,path⟩,by simp [n,k],(working_saved a h live f).reload restored,image,lead.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
