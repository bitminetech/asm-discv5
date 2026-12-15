import Proofs.Discv5ShellReceiveMacOSArm64ReceiveSignStage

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

theorem poll_choice_stage (h : Active c s) (target : WaitTarget c.base s mode)
    (single : mode = .immediate ∨ mode = .infinite)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ v, Active c v ∧ Frame s v ∧ v.pc = sitePC c.base 169 ∧
      v.readReg64 .x2 = pollTimeout mode ∧ Stage watch c s v l l 2 [] := by
  rcases single with rfl | rfl
  · change s.pc = sitePC c.base 168 at target
    have step := h.step target (.moveWide .W32 .MOVZ .x2 0 0) (by decide) (by decide +kernel)
    have stage := Stage.silent step current area rfl (n := 1) rfl (by
      intro o m;obtain rfl := List.mem_singleton.mp m;exact ⟨rfl,rfl⟩)
    exact ⟨(linkedProgram c.base).evalInst (.moveWide .W32 .MOVZ .x2 0 0) s,h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,
      advance target,rfl,stage.widen (by decide)⟩
  · change s.pc = sitePC c.base 166 at target
    let ins := Instr.moveWide .W32 .MOVN .x2 0 0
    let u := (linkedProgram c.base).evalInst ins s
    have step := h.step target ins (by decide) (by decide +kernel)
    have next : u.pc = sitePC c.base 167 := advance target
    have act : Active c u := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
    have jump := act.step next (.b 8) (by decide) (by decide +kernel)
    have stage := Stage.silent (step.append jump) current area rfl (n := 2) rfl (by
      intro o m
      simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact ⟨rfl,rfl⟩)
    refine ⟨(linkedProgram c.base).evalInst (.b 8) u,h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,?_,?_,stage⟩
    · change u.pc + 8#64 = _
      rw [next]
      simp [sitePC,BitVec.add_assoc,BitVec.reduceAdd]
    · simp [u,ins,Program.evalInst,execInstWithSvc,execMoveWide,State.advancePC,
        State.setPC,State.readReg64,RegFile.read,RegFile.write,State.writeReg,
        State.writeReg64,pollTimeout]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
