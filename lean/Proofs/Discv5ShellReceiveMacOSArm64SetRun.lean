import Proofs.Discv5ShellReceiveMacOSArm64SetAttach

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

def allocated (c : Context) (s : State) (p : Address) :=
  allocateSetReturn c.process s.mem (some p) (4 * countWords c s) 0

def SetRun (c : Context) (s : State) (old : CancelState) (abi : SetABI)
    (p : Address) (trace : List Observation) (t : State) :=
  ∃ front v tail, trace = front ++ tail ∧ AllocateRun c s old abi (allocated c s p) front v ∧
    Segment c.base c.stop v tail t

structure PreparedSet (c : Context) (s t : State) (p : Address) (x y : BitVec 32) : Prop where
  live : Active c t
  site : t.pc = sitePC c.base 123
  kept : Kept s t
  ready : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  err : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  high : t.readReg32 (.gpr 24) = highFD x y
  pointer : t.mem.read64 (c.sp+264) = p
  image : SetImage t.mem p x.toNat y.toNat
  delta : Changes (setWrites c p x y) s.mem t.mem

theorem set_run (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (abi : SetABI) :
    ∃ trace t, SetRun c s old abi p trace t ∧ trace.length = 32 ∧ PreparedSet c s t p x y := by
  have h := point.active
  have zero : (allocated c s p).memory = fill s.mem p (bitmapBytes x y) := by
    rw [← socket,← queue]; rfl
  have loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event (allocated c s p).memory := by
    rw [zero]
    apply h.loans.bytes
    rw [List.length_replicate]; exact space.span
  obtain ⟨front,v,path,n,live,site,kept,mem,val,high,ready,err⟩ :=
    allocate h point.pc first second old abi (allocated c s p) loans
  rw [socket,queue] at high
  rw [zero] at mem
  rw [if_neg (show (allocated c s p).value ≠ 0 from space.nonnull)] at site
  have changed : Changes (Within p (bitmapBytes x y)) s.mem v.mem := by
    rw [mem]; exact zero_changes ..
  obtain ⟨mid,w,k,run,awake,atMask,args,copy,ptr,reg,flags,code⟩ :=
    attach a ⟨live,site,(changed.writable _ _).trans point.write⟩ (show v.readReg64 .x0 = p from val)
  have init : Changes (setWrites c p x y) s.mem w.mem := by
    rw [copy]; exact (bitmap_change c changed).trans (pointer_change ..)
  have one := (set_frame32 a space init 200 (by decide)).trans socket
  have two := (set_frame32 a space init 208 (by decide)).trans queue
  have area := space.keep init
  obtain ⟨tail,t,l,body,dest,f,writes⟩ := insert_bits a awake atMask area ptr
    (init.readable _ _ first) (init.readable _ _ second) one two
  refine ⟨_,t,⟨front,v,_,rfl,path,run.append body⟩,by simp [n,k,l],
    f.live,dest,(kept.trans args).trans f.kept,f.ready.trans (flags.trans ready),
    f.err.trans (code.trans err),f.high.trans (reg.trans high),?_,?_,
    init.trans (bitmap_change c f.delta)⟩
  · refine (heap_stack area f.delta 264 (by decide)).trans ?_
    rw [copy]; exact read64_write64 _ _ _
  · rw [writes,copy,mem]
    exact set_image _ _ _ _ (bitmap_limit x y) (attached_zero space)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
