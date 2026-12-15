import Proofs.Discv5ShellReceiveMacOSArm64PairReply

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

def pairSign : Instr := .tbz .W32 true .x0 31 212

theorem pair_sign (h : Active c s) (pc : s.pc = sitePC c.base 91) :
    let bad := (s.readReg .W32 .x0).getLsbD 31
    let t := s.setPC (sitePC c.base (if bad then 144 else 92))
    Segment c.base c.stop s [observe pairSign s] t := by
  have path := h.step pc pairSign (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst pairSign s =
      if (s.readReg .W32 .x0).getLsbD 31 then s.setPC (s.pc + 212) else s.advancePC := by
    simp [pairSign,Program.evalInst,execInstWithSvc,State.readReg,State.readReg32,
      BitVec.zeroExtend,BitVec.truncate]
  rw [effect] at path
  dsimp only
  split <;> rename_i sign
  · rw [if_pos sign,pc] at path
    simpa [sitePC,BitVec.add_assoc] using path
  · rw [if_neg sign] at path
    exact (show s.advancePC = s.setPC (sitePC c.base 92) from
      congrArg s.setPC (advance pc)) ▸ path

theorem flags_route (h : Active c s) (pc : s.pc = sitePC c.base 91)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false)
    (first : s.mem.canRead (c.sp+206) 2 = true) (second : s.mem.canRead (c.sp+214) 2 = true)
    {m : Memory} {x y : BitVec 16} (mem : s.mem = reported c m x y) :
    ∃ tr t, tr.length ≤ 6 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (if x ≠ 0 ∨ y = 1 then 147 else 97) ∧
      t.readReg64 (.gpr 22) = x.zeroExtend 64 ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have step := pair_sign h pc
  dsimp only at step
  rw [sign,if_neg (by decide : ¬false = true)] at step
  let a := s.setPC (sitePC c.base 92)
  have f : Frame s a := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have live := h.keep f h.live
  obtain ⟨tr,n,path,good,g,site,flag,err⟩ := pair_dispatch live rfl
    (by rw [live.stack]; exact first) (by rw [live.stack]; exact second)
  obtain ⟨p,q⟩ := reported_flags c m x y
  unfold afterPair at site
  rw [live.stack,f.memory,mem,p,q] at site
  rw [live.stack,f.memory,mem,p] at flag
  exact ⟨_,_,by simp;omega,step.append path,good,f.trans g,site,flag,err⟩

def PairRoute (c : Context) (t : State) : PairPollResult due origin → Prop
  | .error e _ => t.pc = sitePC c.base 144 ∧ t.readReg64 (.gpr 22) = 0 ∧
      t.mem.read32 c.process.errnoAddress = e.toBitVec
  | .socket x _ _ => t.pc = sitePC c.base 147 ∧ t.readReg64 (.gpr 22) = x.zeroExtend 64
  | .elapsed .. => t.pc = sitePC c.base 147 ∧ t.readReg64 (.gpr 22) = 0
  | .unreliableQueue .. => t.pc = sitePC c.base 97 ∧ t.readReg64 (.gpr 22) = 0
  | .pending | .canceled => False

theorem pair_route (h : Active c s) (pc : s.pc = sitePC c.base 91)
    (zero : s.readReg64 (.gpr 22) = 0) (first : s.mem.canRead (c.sp+206) 2 = true)
    (second : s.mem.canRead (c.sp+214) 2 = true)
    {m : Memory} (r : PairPollResult due origin) (out : PairOutput r)
    (value : s.readReg64 .x0 = out.value) (mem : s.mem = pairMemory c m r) :
    ∃ tr t, tr.length ≤ 6 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      PairRoute c t r ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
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
      ⟨rfl,zero,?_⟩,rfl⟩
    change s.mem.read32 _ = _
    rw [mem]; exact read_errno_write ..
  | socket x y ready =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]
      change (((readyDescriptorCount x y).truncate 32).zeroExtend 64).getLsbD 31 = false
      unfold readyDescriptorCount
      split <;> split <;> decide
    obtain ⟨tr,t,n,p,a,f,d,b,e⟩ := flags_route h pc sign first second (x := x) (y := y) (m := m) mem
    rw [if_pos (Or.inl ready)] at d
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e⟩
  | elapsed =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]; decide
    obtain ⟨tr,t,n,p,a,f,d,b,e⟩ := flags_route h pc sign first second (x := 0) (y := 1) (m := m) mem
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e⟩
  | unreliableQueue y _ bad =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]; decide
    obtain ⟨tr,t,n,p,a,f,d,b,e⟩ := flags_route h pc sign first second (x := 0) (y := y) (m := m) mem
    rw [if_neg (fun alt => alt.elim (fun nz => nz rfl) bad)] at d
    exact ⟨tr,t,n,p,a,f,⟨d,b⟩,e⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
