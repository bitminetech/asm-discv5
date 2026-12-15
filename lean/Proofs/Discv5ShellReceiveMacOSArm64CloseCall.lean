import Proofs.Discv5ShellReceiveMacOSArm64RegistrationRun
import Proofs.Discv5ShellReceiveMacOSArm64Callback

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

/-- Cancellation may enter the same handler with a different stack and link. -/
structure Entry (c : Timer.Context) (s : State) : Prop where
  image : Loaded Linked.words c.base s.mem
  imports : ResolvedImports (c.base - Linked.base) c.exports s.mem
  slide : (c.base - Linked.base) &&& 0xfff#64 = 0
  outside : ∀ i : Slot, sitePC c.base i.val ≠ c.stop
  live : s.status = .Running

def Saved (s t : State) :=
  ∀ i : BitVec 5, 18 ≤ i.toNat → i ≠ 30 → t.regs.read i = s.regs.read i

theorem Saved.trans (f : Saved s t) (g : Saved t u) : Saved s u :=
  fun i h n => (g i h n).trans (f i h n)

theorem Saved.same (h : t.regs = s.regs) : Saved s t := fun _ _ _ => by rw [h]

structure Stable (s t : State) : Prop where
  saved : Saved s t
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  link : t.readReg64 .lr = s.readReg64 .lr
  live : t.status = s.status

theorem Stable.trans (f : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨f.saved.trans g.saved,g.memory.trans f.memory,g.stack.trans f.stack,g.link.trans f.link,
   g.live.trans f.live⟩

theorem Entry.advance (e : Entry c s) (f : Stable s t) : Entry c t :=
  ⟨by rw [f.memory]; exact e.image,by rw [f.memory]; exact e.imports,e.slide,e.outside,
    f.live.trans e.live⟩

theorem Entry.step {n : Nat} (e : Entry c s) (pc : s.pc = sitePC c.base n)
    (ins : Instr) (fit : n < Linked.words.length)
    (decoded : decode (Linked.words[n]'fit) = some ins) :
    Segment c.base c.stop s [observe ins s] ((linkedProgram c.base).evalInst ins s) :=
  linked_step e.image e.live (pc ▸ e.outside ⟨n,fit⟩) ⟨n,fit⟩ pc decoded

theorem Stable.reg (s : State) (r : BitVec 5) (v : Address) (small : r.toNat < 18) :
    Stable s (s.writeReg64 (.gpr r) v).advancePC := by
  have ne : r ≠ 30#5 := by intro h; rw [h] at small; contradiction
  have general : r ≠ 31#5 := by intro h; rw [h] at small; contradiction
  refine ⟨?_,rfl,rfl,?_,rfl⟩
  · intro i hi _
    have apart : i ≠ r := by intro eq; rw [eq] at hi; omega
    simp [State.advancePC,State.writeReg64,RegFile.read,RegFile.write,apart,general]
  · simp [State.advancePC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      general,Ne.symm ne]

def closeImage : Image (BitVec 32) := armImages[21]

def jump (c : Timer.Context) (s : State) :=
  (linkedProgram c.base).evalInst (invocationInstruction closeImage) s

def closeAPI (c : Timer.Context) (s : State) := atPlatform closeImage c.exports (jump c s)

structure CloseRun (c : Timer.Context) (s : State) (fd : UInt32) (abi : ABICompletion)
    (result : ServiceReturn) (trace : List Observation) (t : State) : Prop where
  transfer : Segment c.base c.stop s [observe (invocationInstruction closeImage) s] (jump c s)
  stub : ImportedExec c.base (c.base - Linked.base) closeImage (jump c s) trace (closeAPI c s)
  named : (closeAPI c s).pc = c.exports "_close$NOCANCEL"
  argument : request (.common .closeQueue) (closeAPI c s) = .common (.close fd)
  link : (closeAPI c s).readReg64 .lr = s.readReg64 .lr
  resume : t = ARM64.resume (closeAPI c s) abi result

theorem tail_close (e : Entry c s) (pc : s.pc = sitePC c.base 231)
    (fd : UInt32) (arg : request (.common .closeQueue) s = .common (.close fd))
    (abi : ABICompletion) (result : ServiceReturn) :
    ∃ tr t, tr.length = 3 ∧ CloseRun c s fd abi result tr t ∧ Saved s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = result.memory ∧ t.readReg64 .x0 = result.value := by
  have present : closeImage ∈ armImages := List.getElem_mem (by decide : 21 < armImages.length)
  obtain ⟨tr,call,stub,n,name,stack,_,live,link⟩ := invocation_transfer present e.image e.imports
    e.slide (show s.pc = c.base + BitVec.ofNat 64 closeImage.callOffset from pc) e.live
    (pc ▸ e.outside ⟨231,by decide⟩)
  have lr : (closeAPI c s).readReg64 .lr = s.readReg64 .lr := link
  obtain ⟨ret,sp,value,mem,status,regs⟩ :=
    native_return_aapcs {abi with value := result.value} (closeAPI c s) result.memory
  refine ⟨tr,_,n,⟨call,stub,name,?_,lr,rfl⟩,?_,ret.trans lr,sp.trans stack,
    status.trans (live.trans e.live),mem,value⟩
  · exact arg
  · intro i hi ne
    refine (regs i hi ne).trans ?_
    have different : i ≠ 16#5 := by intro same; rw [same] at hi; contradiction
    change ((s.writeReg64 (.gpr 16) (c.exports closeImage.symbol)).regs.read i) = _
    simp [State.writeReg64,RegFile.read,RegFile.write,different]

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
