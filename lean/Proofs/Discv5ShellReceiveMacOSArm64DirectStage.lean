import Proofs.Discv5ShellReceiveMacOSArm64ParcelStage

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


open Cleanup (closeImage CloseResult descriptor closeArg Stable)

theorem finish_stage {fd : UInt32} {res : CloseResult}
    (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 230) (stack : s.sp = c.sp)
    (h : Cleanup.FinishRun c s fd abi res tr t)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c closeImage) 13 [closeCheck c fd (s.readReg64 .lr) abi res] := by
  obtain ⟨_,_,move,call⟩ := h
  have lead : Stage watch c s (closeArg s) l l 1 [] := by
    apply Stage.silent move current area rfl rfl
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  have f : Stable s (closeArg s) :=
    Stable.reg s 0 (((s.readReg64 (.gpr 10)).truncate 32).zeroExtend 64) (by decide)
  have next : (closeArg s).pc = sitePC c.base 231 := advance pc
  have last := close_tail_stage (e.advance f) next (f.stack.trans stack) call lead.loaded area
  rw [f.link] at last
  exact lead.append last

theorem direct_stage (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (empty : Cleanup.bitmapWord s = 0) (abi : ABICompletion) (r : CloseResult)
    (ptr : ParcelReads watch c s) (stack : s.sp = c.sp)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, Cleanup.DirectRun c s abi r trace t ∧ trace.length = 8 ∧
      Cleanup.Restored s t ∧ t.mem = s.mem.write32 c.process.errnoAddress r.errno ∧
      Stage watch c s t l (l.advance c closeImage) 16
        [closeCheck c (UInt32.ofBitVec (descriptor s)) (s.readReg64 .lr) abi r] := by
  obtain ⟨front,v,n,run,f,site,_,fd,first⟩ := dispatch_stage e pc bitmap queue ptr current area
  rw [Cleanup.callbackDest,if_pos empty] at site
  obtain ⟨tail,t,path,m,restored,mem⟩ := Cleanup.finish (e.advance f) site _ fd abi r
  have last := finish_stage (e.advance f) site (f.stack.trans stack) path first.loaded area
  rw [f.link] at last
  rw [f.memory] at mem
  exact ⟨_,t,⟨front,v,tail,rfl,run,path⟩,by simp [n,m],restored.before f,mem,first.append last⟩

theorem close_direct_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 154)
    (arg : s.readReg64 .x0 = c.sp+208) (buf : CloseSpace c s.mem)
    (abi : ABICompletion) (r : CloseResult) (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, LocalRun c s abi r tr t ∧ tr.length = 9 ∧ Active c t ∧ t.pc = sitePC c.base 155 ∧
      Kept s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.mem = s.mem.write32 c.process.errnoAddress r.errno ∧
      Stage watch c s t l (l.advance c closeImage) 17
        [closeCheck c (UInt32.ofBitVec (s.mem.read32 (c.sp+208))) (sitePC c.base 155) abi r] := by
  obtain ⟨run,entry,start,ret,sp,mem,ptr,kept,count,error⟩ := child_call h pc arg
  let u := child c.base s
  have addr : u.readReg64 .x0 + 56 = c.sp+264 := by
    rw [show u.readReg64 .x0 = _ from ptr, BitVec.add_assoc]; rfl
  have bitmap : u.mem.canRead (u.readReg64 .x0 + 56) 8 = true := by
    rw [addr,show u.mem = _ from mem]; exact buf.bitmap
  have fd : u.mem.canRead (u.readReg64 .x0) 4 = true := by
    rw [show u.readReg64 .x0 = _ from ptr,show u.mem = _ from mem]; exact buf.queue
  have empty : Cleanup.bitmapWord u = 0 := by
    rw [Cleanup.bitmapWord,addr,show u.mem = _ from mem]; exact buf.empty
  have lead : Stage watch c s u l l 1 [] := by
    apply Stage.silent run current area mem rfl
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  obtain ⟨trace,t,path,n,f,writes,last⟩ :=
    direct_stage entry start bitmap fd empty abi r (parcel_frame area ptr) (sp.trans h.stack) lead.loaded area
  rw [descriptor,ptr,mem,ret] at last
  rw [mem] at writes
  have args : Kept u t := ⟨f.saved 19 (by decide) (by decide),
    f.saved 20 (by decide) (by decide),f.saved 21 (by decide) (by decide)⟩
  have active := h.replace (f.stack.trans sp) (kept.trans args) f.live
    (by rw [writes];exact h.loans.word a.errno _)
  refine ⟨_,t,⟨trace,rfl,run,?_,path⟩,?_,active,f.pc.trans ret,kept.trans args,
    (f.saved 22 (by decide) (by decide)).trans count,(f.saved 23 (by decide) (by decide)).trans error,
    writes,lead.append last⟩
  · rw [Cleanup.descriptor,ptr,mem]
  · simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
