import Proofs.Discv5ShellReceiveMacOSArm64CloseCall

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages Image)

namespace Cleanup

variable {c : Timer.Context} {s t u : State}

def bitmapWord (s : State) := s.mem.read64 (s.readReg64 .x0 + 56)
def descriptor (s : State) := s.mem.read32 (s.readReg64 .x0)

def parcel (s : State) :=
  let u := (s.writeReg64 (.gpr 9) (bitmapWord s)).advancePC
  (u.writeReg32 (.gpr 10) (descriptor s)).advancePC

theorem read_parcel (e : Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr (parcel s) ∧
      Stable s (parcel s) ∧ (parcel s).pc = sitePC c.base 225 := by
  have first : (linkedProgram c.base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 56)) s =
      (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 56))).advancePC := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 56) 8 then _ else _) = _
    rw [bitmap]
    rfl
  let u := (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 56))).advancePC
  have second : (linkedProgram c.base).evalInst (.ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0)) u =
      (u.writeReg32 (.gpr 10) (s.mem.read32 (s.readReg64 .x0))).advancePC := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 0#64) 4 then _ else _) = _
    rw [BitVec.add_zero, queue]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    simp [u, State.writeReg, State.writeReg64, State.readReg64, State.writeReg32,
      State.advancePC, RegFile.read, RegFile.write, BitVec.add_zero, BitVec.truncate,
      BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have a := e.step pc (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 56)) (by decide) (by decide +kernel)
  rw [first] at a
  have f : Stable s u := Stable.reg s 9 (bitmapWord s) (by decide)
  have g : Stable u (parcel s) := Stable.reg u 10 ((descriptor s).zeroExtend 64) (by decide)
  have p : u.pc = sitePC c.base 224 := Timer.advance pc
  have b := (e.advance f).step p (.ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0))
    (by decide) (by decide +kernel)
  rw [second] at b
  exact ⟨_,rfl,a.append b,f.trans g,Timer.advance p⟩

def callbackDest (s : State) : Nat := if bitmapWord s = 0 then 230 else 226

theorem dispatch (e : Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    ∃ tr t, tr.length = 3 ∧ Segment c.base c.stop s tr t ∧ Stable s t ∧
      t.pc = sitePC c.base (callbackDest s) ∧ t.readReg64 (.gpr 9) = bitmapWord s ∧
      t.readReg64 (.gpr 10) = (descriptor s).zeroExtend 64 := by
  obtain ⟨tr,n,path,f,p⟩ := read_parcel e pc bitmap queue
  let v := parcel s
  have b := (e.advance f).step p callbackRoute (by decide) (by decide +kernel)
  let t := v.setPC (sitePC c.base (callbackDest s))
  have branch : (linkedProgram c.base).evalInst callbackRoute v = t := by
    simp only [callbackRoute,Program.evalInst,execInstWithSvc,State.readReg]
    rw [show v.readReg64 (.gpr 9) = bitmapWord s from rfl]
    have site : v.pc = sitePC c.base 225 := p
    by_cases h : bitmapWord s = 0#64 <;>
      simp [h,t,callbackDest,State.setPC,State.advancePC,site,sitePC,BitVec.add_assoc]
  change Segment _ _ _ _ ((linkedProgram c.base).evalInst callbackRoute v) at b
  rw [branch] at b
  refine ⟨_,t,?_,path.append b,f.trans ⟨Saved.same rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  simp [n]

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
