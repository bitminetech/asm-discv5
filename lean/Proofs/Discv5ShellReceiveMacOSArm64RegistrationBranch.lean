import Proofs.Discv5ShellReceiveMacOSArm64Receipt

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

def failedTest : Instr := .tbz .W32 true .x0 31 260
def receiptTest : Instr := .cbz .W64 true (.gpr 23) 264

theorem register_sign (h : Active c s) (pc : s.pc = sitePC c.base 78) :
    let bad := (s.readReg .W32 .x0).getLsbD 31
    ∃ tr t, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (if bad then 144 else 80) ∧ t.readReg64 (.gpr 22) = 0 := by
  have first := h.step pc (.moveWide .W32 .MOVZ (.gpr 22) 0 0) (by decide) (by decide +kernel)
  let v := clearCount s
  have f : Frame s v := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  have a := h.keep f h.live
  have site : v.pc = sitePC c.base 79 := advance pc
  have second := a.step site failedTest (by decide) (by decide +kernel)
  let bad := (s.readReg .W32 .x0).getLsbD 31
  let t := v.setPC (sitePC c.base (if bad then 144 else 80))
  have effect : (linkedProgram c.base).evalInst failedTest v = t := by
    have sign : (linkedProgram c.base).evalInst failedTest v =
        if (v.readReg .W32 .x0).getLsbD 31 then v.setPC (v.pc + 260) else v.advancePC := by
      simp [failedTest, Program.evalInst, execInstWithSvc, State.readReg, State.readReg32,
        BitVec.zeroExtend, BitVec.truncate]
    rw [sign,show (v.readReg .W32 .x0).getLsbD 31 = bad from rfl]
    unfold t
    split <;> simp [State.advancePC,State.setPC,site,sitePC,BitVec.add_assoc]
  rw [effect] at second
  exact ⟨_,t,rfl,first.append second,h.keep (t := t) ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,
    ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

def readData (s : State) :=
  (s.writeReg64 (.gpr 23) (s.mem.read64 (s.sp + 128))).advancePC

theorem receipt_branch (h : Active c s) (pc : s.pc = sitePC c.base 80)
    (read : s.mem.canRead (c.sp+128) 8 = true) :
    let value := s.mem.read64 (c.sp+128)
    ∃ tr t, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (if value = 0 then 82 else 147) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = value := by
  let load : Instr := .ldr .W64 .X64 false (.gpr 23) (.Offset .sp 128)
  have first := h.step pc load (by decide) (by decide +kernel)
  have loaded : (linkedProgram c.base).evalInst load s = readData s :=
    stackLoad64 c.base s (.gpr 23) 128 h.aligned (by rw [h.stack]; exact read)
  rw [loaded] at first
  let v := readData s
  have f : Frame s v := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  have a := h.keep f h.live
  have site : v.pc = sitePC c.base 81 := advance pc
  have second := a.step site receiptTest (by decide) (by decide +kernel)
  let value := s.mem.read64 (c.sp+128)
  have field : v.readReg64 (.gpr 23) = value := by unfold value; rw [← h.stack]; rfl
  let t := v.setPC (sitePC c.base (if value = 0 then 82 else 147))
  have effect : (linkedProgram c.base).evalInst receiptTest v = t := by
    change (if (v.readReg64 (.gpr 23) == 0#64) != true then v.setPC (v.pc+264) else v.advancePC) = _
    rw [field]
    by_cases zero : value = 0
    · simp [t,zero,State.advancePC,State.setPC,site,sitePC,BitVec.add_assoc]
    · have ne : value ≠ 0#64 := zero
      simp [t,ne,site,sitePC,BitVec.add_assoc]
  rw [effect] at second
  exact ⟨_,t,rfl,first.append second,h.keep (t := t) ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,
    ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,field⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
