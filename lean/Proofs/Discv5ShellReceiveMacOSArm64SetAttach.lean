import Proofs.Discv5ShellReceiveMacOSArm64SetFrame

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

open Discv5.Zero.ARM64 (fill)

def keepPointer : Instr := .logicalShift .W64 .ORR (.gpr 11) .xzr .x0 .LSL 0

theorem copy_pointer (base : Address) (s : State) :
    (linkedProgram base).evalInst keepPointer s =
      (s.writeReg64 (.gpr 11) (s.readReg64 .x0)).advancePC := by
  simp [keepPointer,Program.evalInst,execInstWithSvc,State.readReg,evalLogical,shiftVal,shift64,
    State.writeReg,State.readReg64]

theorem attach (a : Area c) (point : WritePoint c s 109) (ptr : s.readReg64 .x0 = p) :
    ∃ tr t, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 111 ∧ Kept s t ∧ t.mem = s.mem.write64 (c.sp+264) p ∧
      t.readReg64 (.gpr 11) = p ∧ t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have h := point.active
  have e : (linkedProgram c.base).evalInst (.str .X64 .x0 (.Offset .sp 264)) s =
      (s.setMem (s.mem.write64 (c.sp+264) p)).advancePC := by
    rw [← h.stack,← ptr]
    exact localStore c.base s .X64 .x0 264 h.aligned (point.grant 264 8 (by decide))
  have first := h.step point.pc (.str .X64 .x0 (.Offset .sp 264)) (by decide) (by decide +kernel)
  rw [e] at first
  let v := (s.setMem (s.mem.write64 (c.sp+264) p)).advancePC
  have access : Access c s.mem := ⟨h.loans,point.write⟩
  have live : Active c v := h.replace rfl (Kept.of_regs rfl) h.live
    (access.store p (a.frame.subspan 264 8 (by decide))).loans
  have site : v.pc = sitePC c.base 110 := advance point.pc
  have second := live.step site keepPointer (by decide) (by decide +kernel)
  rw [copy_pointer,show v.readReg64 .x0 = p from ptr] at second
  let t := (v.writeReg64 (.gpr 11) p).advancePC
  have f : Frame v t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  exact ⟨_,t,rfl,first.append second,live.keep f live.live,advance site,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem insert_bits (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 111)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (socket : s.mem.read32 (c.sp+200) = x) (queue : s.mem.read32 (c.sp+208) = y) :
    ∃ tr t, tr.length = 12 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 123 ∧
      SetStep c s t p x y ∧ t.mem = setBits s.mem p x.toNat y.toNat := by
  obtain ⟨front,v,n,path,site,d,mem⟩ := store_socket h pc space ptr first socket
  have fd := (set_frame32 a space (bitmap_change c d.delta) 208 (by decide)).trans queue
  obtain ⟨tail,t,k,run,dest,f,writes⟩ := store_queue d.live site (space.keep d.delta)
    (d.pointer.trans ptr) (d.delta.readable _ _ second) fd
  refine ⟨_,t,by simp [n,k],path.append run,dest,d.trans f,?_⟩
  rw [writes,mem]; rfl

theorem attached_zero (space : SetSpace c m p x y) (i : Nat) (hi : i < selectWords x.toNat y.toNat) :
    readSet ((fill m p (bitmapBytes x y)).write64 (c.sp+264) p) p i = 0 := by
  refine Eq.trans (Discv5.ENREndpoint.ARM64.read32_same _ ?_) (filled_word m p _ i hi)
  intro j hj
  apply write64_outside
  rintro ⟨k,hk,eq⟩
  apply space.free (setAddress p i+BitVec.ofNat 64 j)
  · exact ⟨264+k,by omega,by rw [eq,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact ⟨4*i+j,by unfold bitmapBytes;omega,by unfold setAddress;rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
