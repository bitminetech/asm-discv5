import Proofs.Discv5ShellReceiveMacOSArm64AllocateGuard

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


theorem size_stage (h : Active c s) (pc : s.pc = sitePC c.base 104)
    {x y : BitVec 32} (fd : s.readReg32 (.gpr 24) = highFD x y)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, trace.length = 3 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 107 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD x y ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      request (.common .allocateSet) t = .common (.allocate (setSize x y) 4) ∧
      Stage watch c s t l l 3 [] := by
  let v := highFD x y >>> 5
  let a := put32 s 0 v
  let b := put32 a 0 (v+1)
  let t := put32 b 1 4
  have first := h.step pc (quotient 0 24) (by decide) (by decide +kernel)
  rw [shift_fd _ _ _ _ fd] at first
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 105 := advance pc
  have second := ha.step na (plusOne 0) (by decide) (by decide +kernel)
  rw [plus_one _ _ _ (placed_low s 0 v (by decide))] at second
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 106 := advance na
  have third := hb.step nb (.moveWide .W32 .MOVZ .x1 4 0) (by decide) (by decide +kernel)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,(first.append second).append third,h.keep f h.live,advance nb,f,fd,rfl,rfl,?_,?_⟩
  · have count : t.readReg64 (.gpr 0) = setSize x y :=
      (placed32 a 0 (v+1) (by decide)).trans (alloc_count x y)
    change Request.common (.allocate (t.readReg64 (.gpr 0)) 4) = _
    rw [count]
  · apply Stage.silent ((first.append second).append third) current area f.memory rfl
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with (rfl|rfl)|rfl <;> exact ⟨rfl,rfl⟩

theorem select_enter_stage (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (guard : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, SelectEnter c s old guard trace t ∧ trace.length = 13 ∧ Active c t ∧
      t.pc = sitePC c.base 107 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD (socketFD c s) (queueFD c s) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      request (.common .allocateSet) t = .common (.allocate (BitVec.ofNat 64 (countWords c s)) 4) ∧
      Stage watch c s t l (l.advance c allocationGuard.site.image) 21 [maskCheck c 97 old guard] := by
  obtain ⟨front,v,run,n,a,site,f,ready,err,lead⟩ :=
    mask_stage allocationGuard h pc old guard current area
  obtain ⟨mid,w,k,path,live,atSize,g,fd,count,code,midStage⟩ := maximum_stage a site
    (by rw [f.memory]; exact first) (by rw [f.memory]; exact second) lead.loaded area
  obtain ⟨last,t,m,body,act,target,d,max,flags,errno,args,tail⟩ := size_stage live atSize fd midStage.loaded area
  rw [f.memory] at max args
  exact ⟨_,t,⟨front,v,_,rfl,run,path.append body⟩,by simp [n,k,m],act,target,(f.trans g).trans d,
    max,flags.trans (count.trans ready),errno.trans (code.trans err),args,(lead.append midStage).append tail⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
