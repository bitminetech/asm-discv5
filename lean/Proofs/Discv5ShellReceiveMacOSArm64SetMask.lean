import Proofs.Discv5ShellReceiveMacOSArm64SetSpace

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

def setMask : Instr := .dataProc2 .W32 .LSLV (.gpr 12) (.gpr 12) (.gpr 9)

theorem shift_bit (base : Address) (s : State) (x : BitVec 32)
    (word : s.readReg32 (.gpr 9#5) = x) (one : s.readReg32 (.gpr 12#5) = 1#32) :
    (linkedProgram base).evalInst setMask s = put32 s 12 (maskWord x.toNat) := by
  simp [setMask,Program.evalInst,execInstWithSvc,shift32,State.readReg,put32,maskWord,word,one]

structure MaskSite (slot : Nat) (off : Address) : Prop where
  fit : slot+3 < Linked.words.length
  load : decode (Linked.words[slot]'(by have := fit; omega)) = some (loadFD 9 off)
  index : decode (Linked.words[slot+1]'(by have := fit; omega)) = some (quotient 10 9)
  one : decode (Linked.words[slot+2]'(by have := fit; omega)) =
    some (.moveWide .W32 .MOVZ (.gpr 12) 1 0)
  shift : decode (Linked.words[slot+3]'fit) = some setMask

theorem socket_mask : MaskSite 111 200 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem queue_mask : MaskSite 116 208 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

structure StableSet (s t : State) : Prop where
  frame : Frame s t
  ready : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  err : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  high : t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24)
  pointer : t.readReg64 (.gpr 11) = s.readReg64 (.gpr 11)

theorem mask_run {slot : Nat} {off : Address} (i : MaskSite slot off)
    (h : Active c s) (pc : s.pc = sitePC c.base slot) (read : s.mem.canRead (c.sp+off) 4 = true) :
    let x := s.mem.read32 (c.sp+off)
    ∃ tr t, tr.length = 4 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base (slot+4) ∧ StableSet s t ∧ t.readReg32 (.gpr 10) = x >>> 5 ∧
      t.readReg32 (.gpr 12) = maskWord x.toNat := by
  have fit := i.fit
  let x := s.mem.read32 (c.sp+off)
  let a := put32 s 9 x
  let b := put32 a 10 (x >>> 5)
  let d := put32 b 12 1
  let t := put32 d 12 (maskWord x.toNat)
  have first := h.step pc _ (by omega) i.load
  rw [stack_fd c s _ _ h read] at first
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base (slot+1) := advance pc
  have second := ha.step na _ (by omega) i.index
  have fd : a.readReg32 (.gpr 9) = x := placed_low s 9 x (by decide)
  rw [shift_fd _ _ _ _ fd] at second
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base (slot+2) := advance na
  have third := hb.step nb _ (by omega) i.one
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base (slot+3) := advance nb
  have last := hd.step nd _ fit i.shift
  rw [shift_bit _ d x fd (placed_low b 12 1 (by decide))] at last
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  exact ⟨_,t,rfl,((first.append second).append third).append last,h.keep f h.live,advance nd,
    ⟨f,rfl,rfl,rfl,rfl⟩,placed_low a 10 _ (by decide),placed_low d 12 _ (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
