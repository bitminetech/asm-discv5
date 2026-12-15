import Proofs.Discv5ShellReceiveMacOSArm64SelectMath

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

def put32 (s : State) (i : BitVec 5) (v : BitVec 32) :=
  (s.writeReg .W32 (.gpr i) (v.zeroExtend 64)).advancePC

theorem placed32 (s : State) (i : BitVec 5) (v : BitVec 32) (valid : i ≠ 31#5) :
    (put32 s i v).readReg64 (.gpr i) = v.zeroExtend 64 := by
  simp [put32,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,valid]

theorem placed_low (s : State) (i : BitVec 5) (v : BitVec 32) (valid : i ≠ 31#5) :
    (put32 s i v).readReg32 (.gpr i) = v := by
  rw [State.readReg32,placed32 s i v valid]
  simp [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]

def loadFD (i : BitVec 5) (off : Address) : Instr :=
  .ldr .W32 .W32 false (.gpr i) (.Offset .sp off)

theorem stack_fd (c : Context) (s : State) (i : BitVec 5) (off : Address)
    (h : Active c s) (read : s.mem.canRead (c.sp+off) 4 = true) :
    (linkedProgram c.base).evalInst (loadFD i off) s =
      put32 s i (s.mem.read32 (c.sp+off)) := by
  rw [← h.stack] at read ⊢
  exact localLoad32 c.base s (.gpr i) off h.aligned read

theorem maximum_fd (h : Active c s) (pc : s.pc = sitePC c.base 100)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true) :
    let x := s.mem.read32 (c.sp+200)
    let y := s.mem.read32 (c.sp+208)
    ∃ trace t, trace.length = 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 104 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD x y ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  let x := s.mem.read32 (c.sp+200)
  let y := s.mem.read32 (c.sp+208)
  let a := put32 s 9 x
  let b := put32 a 10 y
  have p := h.step pc (loadFD 9 200) (by decide) (by decide +kernel)
  rw [stack_fd c s _ _ h first] at p
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 101 := advance pc
  have q := ha.step na (loadFD 10 208) (by decide) (by decide +kernel)
  rw [stack_fd c a _ _ ha second] at q
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 102 := advance na
  let d := (linkedProgram c.base).evalInst cmpFD b
  have r := hb.step nb cmpFD (by decide) (by decide +kernel)
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 103 := advance nb
  have k := hd.step nd chooseFD (by decide) (by decide +kernel)
  have left : b.readReg32 (.gpr 9) = x := placed_low s 9 x (by decide)
  have right := placed_low a 10 y (by decide)
  rw [choose_fd _ _ _ _ left right] at k
  let t := put32 d 24 (highFD x y)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  exact ⟨_,t,rfl,((p.append q).append r).append k,h.keep f h.live,advance nd,f,
    placed_low d 24 _ (by decide),rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
