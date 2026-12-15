import Proofs.Discv5ShellReceiveMacOSArm64TailStage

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


open Cleanup (parcel bitmapWord descriptor callbackDest)

/-- The cancellation record can remain in the interrupted frame while
the binder uses the dispatcher stack. Only the two parcel fields are read. -/
def ParcelReads (watch : Address → Prop) (c : Context) (s : State) :=
  ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) →
    Apart a (s.readReg64 .x0 + 56) 8 ∧ Apart a (s.readReg64 .x0) 4

theorem parcel_frame (area : LoadArea watch c) (ptr : s.readReg64 .x0 = c.sp+208) :
    ParcelReads watch c s := by
  intro addr m
  have frame := (area.data _ m).1
  rw [ptr,BitVec.add_assoc]
  exact ⟨frame.subspan 264 8 (by decide),frame.subspan 208 4 (by decide)⟩

theorem parcel_stage (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (ptr : ParcelReads watch c s)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s (parcel s) l l 2 [] := by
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
  have f : Cleanup.Stable s u := Cleanup.Stable.reg s 9 (bitmapWord s) (by decide)
  have g : Cleanup.Stable u (parcel s) := Cleanup.Stable.reg u 10 ((descriptor s).zeroExtend 64) (by decide)
  have p : u.pc = sitePC c.base 224 := Timer.advance pc
  have b := (e.advance f).step p (.ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0))
    (by decide) (by decide +kernel)
  rw [second] at b
  apply Stage.segment (a.append b) current (current.same (f.trans g).memory) area
  intro addr m o ho
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl
  · exact DataApart.load (ptr _ m).1
  · apply DataApart.load
    change Apart addr (s.readReg64 .x0 + 0#64) 4
    rw [BitVec.add_zero]
    exact (ptr _ m).2

theorem dispatch_stage (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (ptr : ParcelReads watch c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length = 3 ∧ Segment c.base c.stop s tr t ∧ Cleanup.Stable s t ∧
      t.pc = sitePC c.base (callbackDest s) ∧ t.readReg64 (.gpr 9) = bitmapWord s ∧
      t.readReg64 (.gpr 10) = (descriptor s).zeroExtend 64 ∧ Stage watch c s t l l 3 [] := by
  obtain ⟨tr,n,path,f,p⟩ := Cleanup.read_parcel e pc bitmap queue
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
  have first := parcel_stage e pc bitmap queue ptr current area
  have last : Stage watch c v t l l 1 [] := by
    apply Stage.silent b first.loaded area rfl rfl
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  refine ⟨_,t,?_,path.append b,f.trans ⟨Cleanup.Saved.same rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,first.append last⟩
  simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
