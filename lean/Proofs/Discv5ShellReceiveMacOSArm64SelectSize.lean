import Proofs.Discv5ShellReceiveMacOSArm64SelectHigh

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

def quotient (dst src : BitVec 5) : Instr := .bitfield .W32 .UBFM (.gpr dst) (.gpr src) 5 31
def plusOne (src : BitVec 5) : Instr := .addSubImm .W32 .ADD .x0 (.gpr src) 1 false

theorem shift_fd (base : Address) (s : State) (dst src : BitVec 5)
    {v : BitVec 32} (word : s.readReg32 (.gpr src) = v) :
    (linkedProgram base).evalInst (quotient dst src) s = put32 s dst (v >>> 5) := by
  change (s.writeReg .W32 (.gpr dst) (evalBitfield .W32 .UBFM (s.readReg .W32 (.gpr dst))
    ((s.readReg32 (.gpr src)).zeroExtend 64) 5 31)).advancePC = _
  rw [word,shift_index]; rfl

theorem plus_one (base : Address) (s : State) (src : BitVec 5)
    {v : BitVec 32} (word : s.readReg32 (.gpr src) = v) :
    (linkedProgram base).evalInst (plusOne src) s = put32 s 0 (v + 1) := by
  rw [← word]
  simp [plusOne,put32,Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,
    State.writeReg,Discv5.ENRTextDecode.ARM64.add32,BitVec.truncate,BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le]

def setSize (x y : BitVec 32) := BitVec.ofNat 64 (selectWords x.toNat y.toNat)

theorem select_size (h : Active c s) (pc : s.pc = sitePC c.base 104)
    {x y : BitVec 32} (fd : s.readReg32 (.gpr 24) = highFD x y) :
    ∃ trace t, trace.length = 3 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 107 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD x y ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      request (.common .allocateSet) t = .common (.allocate (setSize x y) 4) := by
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
  refine ⟨_,t,rfl,(first.append second).append third,h.keep f h.live,advance nb,f,fd,rfl,rfl,?_⟩
  have count : t.readReg64 (.gpr 0) = setSize x y :=
    (placed32 a 0 (v+1) (by decide)).trans (alloc_count x y)
  change Request.common (.allocate (t.readReg64 (.gpr 0)) 4) = _
  rw [count]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
