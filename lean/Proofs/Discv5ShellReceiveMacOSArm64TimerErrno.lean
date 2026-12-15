import Proofs.Discv5ShellReceiveMacOSArm64QueueCall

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

abbrev ErrnoSite (slot : Nat) := Service.Site slot (.common .errnoPointer)

def capture : Instr := .logicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0

def storeError (s : State) :=
  ((readErrno s).writeReg32 (.gpr 23) (s.mem.read32 (s.readReg64 .x0))).advancePC

theorem capture_execution (base : Address) (s : State) :
    (linkedProgram base).evalInst capture (readErrno s) = storeError s := by
  simp [capture, Program.evalInst, execInstWithSvc, readErrno, storeError, State.readReg,
    evalLogical, shiftVal, shift32, State.readReg32, State.writeReg, State.readReg64,
    State.writeReg32, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

structure Loads (slot : Nat) : Prop where
  fits : slot+2 < Linked.words.length
  load : decode (Linked.words[slot+1]'(by have := fits; omega)) = some loadErrno
  move : decode (Linked.words[slot+2]'fits) = some capture

theorem loads_alloc : Loads 140 := ⟨by decide,by decide +kernel,by decide +kernel⟩
theorem loads_timed : Loads 144 := ⟨by decide,by decide +kernel,by decide +kernel⟩
theorem loads_queue : Loads 162 := ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem advance {n : Nat} (p : s.pc = sitePC c.base n) :
    s.pc + 4#64 = sitePC c.base (n+1) := by
  rw [p,sitePC,sitePC,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem errno_steps {slot : Nat} (access : Loads slot) (h : Active c s)
    (pc : s.pc = sitePC c.base (slot+1)) (ptr : s.readReg64 .x0 = c.process.errnoAddress) :
    let t := storeError s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base (slot+3) ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = (s.mem.read32 c.process.errnoAddress).zeroExtend 64 := by
  have first := h.step pc loadErrno (by have := access.fits; omega) access.load
  rw [load_errno_execution _ _ (by rw [ptr];exact h.loans.readable)] at first
  have act : Active c (readErrno s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nextPC : (readErrno s).pc = sitePC c.base (slot+2) := advance pc
  have second := act.step nextPC capture access.fits access.move
  rw [capture_execution] at second
  have frame : Frame s (storeError s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,rfl,first.append second,h.keep frame h.live,advance nextPC,frame,rfl,?_⟩
  rw [← ptr]; rfl

def errnoPointer (c : Context) (s : State) : ServiceReturn := ⟨c.process.errnoAddress,s.mem⟩

def LookupRun {n : Nat} (c : Context) (i : ErrnoSite n) (s : State)
    (abi : ABICompletion) (trace : List Observation) (t : State) :=
  ∃ stub v path, trace = [observe (invocationInstruction i.image) s] ++ stub ++ path ∧
    Invocation c i s (.common .errno) abi (errnoPointer c s) stub v ∧ Segment c.base c.stop v path t

theorem lookup {n : Nat} (i : ErrnoSite n) (access : Loads n) (h : Active c s)
    (pc : s.pc = sitePC c.base n) (abi : ABICompletion) :
    ∃ trace t, LookupRun c i s abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base (n+3) ∧ Frame s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = (s.mem.read32 c.process.errnoAddress).zeroExtend 64 := by
  obtain ⟨stub,v,m,call,post⟩ := invoke i h pc (.common .errno) rfl abi (errnoPointer c s)
  obtain ⟨a,f⟩ := h.unchanged post rfl
  obtain ⟨path,k,run,act,dest,frame,ready,val⟩ := errno_steps access a post.pc post.value
  rw [f.memory] at val
  refine ⟨_,_,⟨stub,v,path,rfl,call,run⟩,?_,act,dest,f.trans frame,ready.trans post.ready,val⟩
  simp [m,k]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
