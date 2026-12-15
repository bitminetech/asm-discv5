import Proofs.Discv5ShellReceiveMacOSArm64SetEnable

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

variable {p : Address} {x y : BitVec 32} {m n : Memory}

def waitSet (p : Address) (x y : BitVec 32) : Request :=
  .common (.select (UInt32.ofNat (selectWidth x.toNat y.toNat)) p 0 0 0)

theorem width_exact (x y : BitVec 32) :
    UInt32.ofBitVec (highFD x y+1) = UInt32.ofNat (selectWidth x.toNat y.toNat) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (highFD x y+1#32).toNat = (BitVec.ofNat 32 (selectWidth x.toNat y.toNat)).toNat
  rw [BitVec.toNat_add,high_nat,BitVec.toNat_ofNat]
  rfl

theorem select_args (h : Active c s) (pc : s.pc = sitePC c.base 126)
    (fd : s.readReg32 (.gpr 24) = highFD x y) (read : s.mem.canRead (c.sp+264) 8 = true)
    (saved : s.mem.read64 (c.sp+264) = p) :
    ∃ trace t, trace.length = 5 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 131 ∧ Frame s t ∧ request (.common .select) t = waitSet p x y ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  let a := put32 s 0 (highFD x y+1)
  let b := (a.writeReg64 .x1 p).advancePC
  let d := (b.writeReg64 .x2 0).advancePC
  let e := (d.writeReg64 (.gpr 3) 0).advancePC
  let t := (e.writeReg64 (.gpr 4) 0).advancePC
  have one := h.step pc (plusOne 24) (by decide) (by decide +kernel)
  rw [plus_one _ _ _ fd] at one
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 127 := advance pc
  have ins : (linkedProgram c.base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .sp 264)) a = b := by
    have word : a.mem.read64 (a.sp+264) = p := by rw [ha.stack]; exact saved
    unfold b
    rw [← word]
    exact stackLoad64 c.base a .x1 264 ha.aligned (by rw [ha.stack];exact read)
  have two := ha.step na (.ldr .W64 .X64 false .x1 (.Offset .sp 264)) (by decide) (by decide +kernel)
  rw [ins] at two
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 128 := advance na
  have three := hb.step nb (.moveWide .W64 .MOVZ .x2 0 0) (by decide) (by decide +kernel)
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 129 := advance nb
  have four := hd.step nd (.moveWide .W64 .MOVZ (.gpr 3) 0 0) (by decide) (by decide +kernel)
  have he : Active c e := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have ne : e.pc = sitePC c.base 130 := advance nd
  have five := he.step ne (.moveWide .W64 .MOVZ (.gpr 4) 0 0) (by decide) (by decide +kernel)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,(((one.append two).append three).append four).append five,h.keep f h.live,
    advance ne,f,?_,rfl,rfl⟩
  change Request.common (.select (UInt32.ofBitVec (a.readReg32 (.gpr 0))) p 0 0 0) = _
  rw [show a.readReg32 (.gpr 0) = _ from placed_low s 0 _ (by decide),width_exact];rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
