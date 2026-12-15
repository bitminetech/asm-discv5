import Proofs.Discv5ShellReceiveMacOSArm64PairCallStage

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

open Discv5.ShellReceive.MacOS.X86_64 (readyDescriptorCount)
variable {origin due : Nat}

theorem flags_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 91)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false)
    (first : s.mem.canRead (c.sp+206) 2 = true) (second : s.mem.canRead (c.sp+214) 2 = true)
    {m : Memory} {x y : BitVec 16} (mem : s.mem = reported c m x y)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length ≤ 6 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (if x ≠ 0 ∨ y = 1 then 147 else 97) ∧
      t.readReg64 (.gpr 22) = x.zeroExtend 64 ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l l 6 [] := by
  have step := pair_sign h pc
  dsimp only at step
  rw [sign,if_neg (by decide : ¬false = true)] at step
  let a := s.setPC (sitePC c.base 92)
  have f : Frame s a := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have live := h.keep f h.live
  obtain ⟨tr,n,path,good,g,site,flag,err,free⟩ := pair_dispatch_access live rfl
    (by rw [live.stack]; exact first) (by rw [live.stack]; exact second)
  have lead := Stage.silent step current area f.memory rfl
    (by intro o m; rw [List.mem_singleton.mp m];exact ⟨rfl,rfl⟩)
  have tail := Stage.segment path lead.loaded (lead.loaded.same g.memory) area (by
    intro addr m o ho
    have frame : Apart addr a.sp 272 := by rw [live.stack];exact (area.data _ m).1
    obtain ⟨rd,wr⟩ := free o ho
    refine ⟨?_,by simp [wr]⟩
    intro p n eq
    rcases rd with r | r | r <;> rw [r] at eq
    · contradiction
    · cases eq; exact frame.subspan 206 2 (by decide)
    · cases eq; exact frame.subspan 214 2 (by decide))
  obtain ⟨p,q⟩ := reported_flags c m x y
  unfold afterPair at site
  rw [live.stack,f.memory,mem,p,q] at site
  rw [live.stack,f.memory,mem,p] at flag
  exact ⟨_,_,by simp;omega,step.append path,good,f.trans g,site,flag,err,
    (lead.append tail).widen (by simp; omega)⟩

theorem pair_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 91)
    (zero : s.readReg64 (.gpr 22) = 0) (first : s.mem.canRead (c.sp+206) 2 = true)
    (second : s.mem.canRead (c.sp+214) 2 = true)
    {m : Memory} (r : PairPollResult due origin) (out : PairOutput r)
    (value : s.readReg64 .x0 = out.value) (mem : s.mem = pairMemory c m r)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length ≤ 6 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      PairRoute c t r ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l l 6 [] := by
  have low : s.readReg .W32 .x0 = (out.value.truncate 32).zeroExtend 64 := by rw [← value]; rfl
  have word := out.low
  cases r with
  | pending | canceled => cases word
  | error e _ =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = true := by
      rw [low,← Option.some.inj word]; decide
    have step := pair_sign h pc
    dsimp only at step
    rw [sign,if_pos rfl] at step
    refine ⟨_,_,by simp,step,h.keep ⟨rfl,Kept.of_regs rfl,rfl⟩ h.live,⟨rfl,Kept.of_regs rfl,rfl⟩,
      ⟨rfl,zero,?_⟩,rfl,(Stage.silent step current area rfl rfl
        (by intro o mem;rw [List.mem_singleton.mp mem];exact ⟨rfl,rfl⟩)).widen (by simp)⟩
    change s.mem.read32 _ = _
    rw [mem]; exact read_errno_write ..
  | socket x y ready =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]
      change (((readyDescriptorCount x y).truncate 32).zeroExtend 64).getLsbD 31 = false
      unfold readyDescriptorCount
      split <;> split <;> decide
    obtain ⟨tr,t,n,p,a,f,d,b,e,stage⟩ := flags_route_stage h pc sign first second (x := x) (y := y) (m := m) mem current area
    rw [if_pos (Or.inl ready)] at d
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e,stage⟩
  | elapsed =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]; decide
    obtain ⟨tr,t,n,p,a,f,d,b,e,stage⟩ := flags_route_stage h pc sign first second (x := 0) (y := 1) (m := m) mem current area
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e,stage⟩
  | unreliableQueue y _ bad =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]; decide
    obtain ⟨tr,t,n,p,a,f,d,b,e,stage⟩ := flags_route_stage h pc sign first second (x := 0) (y := y) (m := m) mem current area
    rw [if_neg (fun alt => alt.elim (fun nz => nz rfl) bad)] at d
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e,stage⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
