import Proofs.Discv5ShellReceiveMacOSArm64FreeStage
import Proofs.Discv5ShellReceiveMacOSArm64FreeClose
import Proofs.Discv5ShellReceiveMacOSArm64DirectStage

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


namespace Cleanup

open Timer
variable {c : Context} {s : State} {l : Loader}

theorem finish_at_stack {t : State} {fd : UInt32} {abi : ABICompletion} {r : CloseResult}
    {tr : List Observation} (path : FinishRun c s fd abi r tr t) (top : Address) :
    FinishRun (callbackContext c top) s fd abi r tr t := by
  obtain ⟨stub,eq,move,call⟩ := path
  exact ⟨stub,eq,move,call.transfer,call.stub,call.named,call.argument,call.link,call.resume⟩

theorem free_close_stage {top : Address} (e : Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (p : Address) (ptr : bitmapWord s = p) (nonnull : p ≠ 0)
    (a : Access c s.mem) (area : Area c) (align : s.spAligned = true)
    (scratch : Scratch c s.mem s.sp) (free : FreeABI) (abi : ABICompletion) (r : CloseResult)
    (arg : ParcelReads watch (callbackContext c top) s) (pos : s.sp = top)
    (current : LoadedAt (callbackContext c top) s l) (load : LoadArea watch (callbackContext c top)) (room : NestedArea (callbackContext c top)) (write : NestedWrite (callbackContext c top) s.mem) :
    ∃ trace t, FreeClose c s p free abi r trace t ∧ trace.length = 15 ∧
      Restored s t ∧ Access c t.mem ∧ Changes (closeWrites c s.sp) s.mem t.mem ∧
      Stage watch (callbackContext c top) s t l ((l.nested (callbackContext c top) freeSite.image).advance (callbackContext c top) closeImage) 31
        [freeCheck (callbackContext c top) p free,closeCheck (callbackContext c top) (UInt32.ofBitVec (descriptor s)) (s.readReg64 .lr) abi r] := by
  obtain ⟨front,v,n,run,f,site,addr,fd,lead⟩ := dispatch_stage (callback_entry_at e top) pc bitmap queue arg current load
  rw [callbackDest,ptr,if_neg nonnull] at site
  have frame : Scratch c v.mem v.sp := by rw [f.memory,f.stack]; exact scratch
  have aligned : v.spAligned = true := by unfold State.spAligned;rw [f.stack];exact align
  obtain ⟨mid,w,release,k,live,atClose,save,stack,link,descriptorWord,mem,access,middle⟩ :=
    free_run_stage (e.advance f) site (by rw [f.memory];exact a) area aligned frame free (f.stack.trans pos)
      lead.loaded load room (by rw [f.memory];exact write)
  rw [addr,ptr] at release middle
  obtain ⟨tail,t,path,j,restored,writes⟩ := finish live atClose _ (descriptorWord.trans fd) abi r
  have last := finish_stage (callback_entry_at live top) atClose (stack.trans (f.stack.trans pos))
    (finish_at_stack path top) middle.loaded load
  rw [link,f.link] at last
  have result : Restored v t :=
    ⟨save.trans restored.saved,restored.pc.trans link,restored.stack.trans stack,restored.live⟩
  have d : Changes (closeWrites c s.sp) s.mem w.mem := by
    rw [mem,← f.stack,← f.memory]; exact free_delta ..
  refine ⟨_,t,⟨front,v,mid,w,tail,rfl,run,release,path⟩,by simp [n,k,j],
    result.before f,by rw [writes];exact access.word r.errno area.errno,?_,(lead.append middle).append last⟩
  rw [writes]
  exact d.word r.errno (a := c.process.errnoAddress) (fun i hi => .inr ⟨i,hi,rfl⟩)

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
