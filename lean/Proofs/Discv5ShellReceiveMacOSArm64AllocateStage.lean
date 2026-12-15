import Proofs.Discv5ShellReceiveMacOSArm64AreaVisit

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


def Loader.allocating (l : Loader) (c : Context) :=
  (l.advance c allocationGuard.site.image).advance c Service.allocate.image

def allocationChecks (c : Context) (old : CancelState) (abi : SetABI) (words : Nat)
    (effect : State → ServiceReturn → Prop) :=
  [maskCheck c 97 old abi.guard,expects (.common .allocateSet)
    (.common (.allocate (BitVec.ofNat 64 words) 4)) c.sp (sitePC c.base 108) abi.allocate effect]

theorem allocate_stage (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (abi : SetABI) (r : ServiceReturn)
    (loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event r.memory)
    (current : LoadedAt c s l) (area : LoadArea watch c)
    {allowed : Address → Prop}
    (keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ allowed a))
    (native : Changes allowed s.mem r.memory)
    (effect : State → ServiceReturn → Prop)
    (output : ∀ writes, Binding.Supported (c.base-Linked.base) c.sp writes →
      ∀ u : State, u.mem = Binding.overlay writes s.mem → effect u (Binding.replyWith writes r)) :
    ∃ trace t, AllocateRun c s old abi r trace t ∧ trace.length = 18 ∧ Active c t ∧
      t.pc = sitePC c.base (if r.value = 0 then 140 else 109) ∧ Kept s t ∧ t.mem = r.memory ∧
      t.readReg64 .x0 = r.value ∧ t.readReg32 (.gpr 24) = highFD (socketFD c s) (queueFD c s) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l (l.allocating c) 34 (allocationChecks c old abi (countWords c s) effect) := by
  obtain ⟨front,u,path,n,a,site,f,high,ready,err,args,lead⟩ :=
    select_enter_stage h pc first second old abi.guard current area
  obtain ⟨stub,v,m,call,post⟩ := invoke Service.allocate a site _ args abi.allocate r
  have act := a.post post loans
  have test := alloc_test act post.pc
  rw [post.value] at test
  let t := v.setPC (sitePC c.base (if r.value = 0 then 140 else 109))
  have g : Frame v t := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have tick : v.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := post.kept 24 (by decide) (by decide)
  have next := call.area_visit a lead.loaded area keep (by rw [f.memory];exact native)
    (effect := effect) (by rw [f.memory];exact output)
  have last : Stage watch c v t (l.allocating c) (l.allocating c) 1 [] := by
    apply Stage.silent test next.stage.loaded area g.memory rfl
    intro o m
    rw [List.mem_singleton] at m
    subst o
    exact ⟨rfl,rfl⟩
  refine ⟨_,t,⟨front,u,stub,v,rfl,path,call,test⟩,by simp [m,n],act.keep g act.live,rfl,
    (f.args.trans post.args).trans g.args,post.memory,post.value,?_,post.ready.trans ready,post.error.trans err,
    (lead.append next.stage).append last⟩
  change (v.readReg64 (.gpr 24)).truncate 32 = _
  rw [tick]; exact high

end Timer

end Discv5.ShellReceive.MacOS.ARM64
