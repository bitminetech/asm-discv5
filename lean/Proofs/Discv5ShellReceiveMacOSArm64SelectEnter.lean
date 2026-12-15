import Proofs.Discv5ShellReceiveMacOSArm64SelectSize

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

theorem reported_socket (c : Context) (m : Memory) (x y : BitVec 16) :
    (reported c m x y).read32 (c.sp+200) = m.read32 (c.sp+200) := by
  have first := (Changes.refl (Within (c.sp+206) 2) m).half x
    (a := c.sp+206) (fun i hi => ⟨i,hi,rfl⟩)
  have second := (Changes.refl (Within (c.sp+214) 2) (m.write16 (c.sp+206) x)).half y
    (a := c.sp+214) (fun i hi => ⟨i,hi,rfl⟩)
  apply Discv5.ENREndpoint.ARM64.read32_same
  intro i hi
  apply Eq.trans (second.cells _ ?_) (first.cells _ ?_)
  · rintro ⟨j,hj,eq⟩
    exact same_offsets (off := 200) (width := 4) (dst := 214) (count := 2)
      c.sp (by decide) (by decide) (by decide) i hi j hj eq.symm
  · rintro ⟨j,hj,eq⟩
    exact same_offsets (off := 200) (width := 4) (dst := 206) (count := 2)
      c.sp (by decide) (by decide) (by decide) i hi j hj eq.symm

theorem ThroughPoll.socket_fd {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {flags : BitVec 16} {nz : flags ≠ 0} {bad : flags ≠ 1}
    {reply : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := samples.origin) flags nz bad)}
    {tr : Trace}
    (run : ThroughPoll s api exports process samples due old abi r reg result wait
      (.unreliableQueue flags nz bad) reply tr t) (b : Buffers s process req) :
    t.mem.read32 (savedBase s+200) = req.socket.descriptor.toUInt32.toBitVec := by
  obtain ⟨_,_,_,_,v,_,_,call,socket,_,_⟩ := run.run
  obtain ⟨_,_,_,w,_,_,_,fds,_,_,written⟩ := call
  rw [written]
  exact (reported_socket (context s exports process) w.mem 0 flags).trans
    (fds.first.trans ((congrArg (BitVec.truncate 32) socket).trans (congrArg UInt32.toBitVec b.fd)))

def socketFD (c : Context) (s : State) := s.mem.read32 (c.sp+200)
def queueFD (c : Context) (s : State) := s.mem.read32 (c.sp+208)
def countWords (c : Context) (s : State) := selectWords (socketFD c s).toNat (queueFD c s).toNat

def SelectEnter (c : Context) (s : State) (old : CancelState) (guard : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ front v tail, trace = front ++ tail ∧ GuardRun allocationGuard c s old guard front v ∧
    Segment c.base c.stop v tail t

theorem select_enter (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (guard : ABICompletion) :
    ∃ trace t, SelectEnter c s old guard trace t ∧ trace.length = 13 ∧ Active c t ∧
      t.pc = sitePC c.base 107 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD (socketFD c s) (queueFD c s) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      request (.common .allocateSet) t = .common (.allocate (BitVec.ofNat 64 (countWords c s)) 4) := by
  obtain ⟨front,v,run,n,a,site,f,ready,err⟩ := guard_run allocationGuard h pc old guard
  obtain ⟨mid,w,k,path,live,atSize,g,fd,count,code⟩ := maximum_fd a site
    (by rw [f.memory]; exact first) (by rw [f.memory]; exact second)
  obtain ⟨last,t,m,body,act,target,d,max,flags,errno,args⟩ := select_size live atSize fd
  rw [f.memory] at max args
  exact ⟨_,t,⟨front,v,_,rfl,run,path.append body⟩,by simp [n,k,m],act,target,(f.trans g).trans d,
    max,flags.trans (count.trans ready),errno.trans (code.trans err),args⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
