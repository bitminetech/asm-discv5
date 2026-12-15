import Proofs.Discv5ShellReceiveMacOSArm64HeadRestore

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

open Discv5.ShellReceive (received)

def ToDatagram (c : Context) (s : State) (old : CancelState) (q : Queue) (abi : ReleaseABI)
    (tr : List Observation) (t : State) :=
  ∃ front v, tr = front ++ [observe afterRestore v] ∧ ReleaseRun c s old q abi front v ∧
    Segment c.base c.stop v [observe afterRestore v] t

theorem release_ready (e : TimerLoans s api exports process) (layout : HeadLayout s exports process q)
    (h : Active (context s exports process) t) (pc : t.pc = sitePC s.pc 147)
    (space : ReleaseSpace (context s exports process) t.mem old q)
    (before : TimerMemory s t process) (raw : HeadPerm s t process)
    (ready : t.readReg .W32 (.gpr 22) ≠ 0) (abi : ReleaseABI) :
    ∃ tr z, ToDatagram (context s exports process) t old q abi tr z ∧ tr.length = 26 ∧
      SavedFrame t z ∧ ReadyFrame s z exports process := by
  obtain ⟨front,v,path,n,act,site,saved,args,count,_,mem,head⟩ := release_run e.area h pc space abi
  have low : v.readReg .W32 (.gpr 22) ≠ 0 := by
    change pollWord (v.readReg64 (.gpr 22)) ≠ _
    rw [count]; exact ready
  have jump := branch act site
  dsimp only at jump
  rw [if_neg low] at jump
  let z := v.setPC (sitePC s.pc 180)
  have f : Frame v z := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have a := act.keep f act.live
  have effects := released_effect layout before raw abi.result mem head
  refine ⟨_,z,⟨front,v,rfl,path,jump⟩,by simp [n],saved_trans saved f.saved,
    effects,a.stack,args.socket.trans before.socket,a.event,?_,a.live,rfl,a.aligned⟩
  rw [a.stack,a.event]; exact a.loans

theorem timed_datagram (e : TimerLoans s api exports process) (b : Buffers s process req)
    (layout : EndpointLayout s process) (f : ReadyFrame s t exports process)
    (receive lookup : ABICompletion) (reply : NativeReceive req) (copy : NativeCopy reply) :
    ∃ tr out, DatagramReplay s.pc (s.readReg64 .lr) t exports process receive lookup reply tr out ∧
      tr.length ≤ 90 ∧ Reloaded t out ∧
      EventImage out.mem (s.readReg64 .x2) (received .macos req reply.reply) := by
  have grants := ready_grants e.wait b layout f receive reply (sender_copy _ _ copy)
  obtain ⟨tr,out,run,n,reloaded,image⟩ :=
    datagram_replay grants.entry receive lookup reply grants.sender grants.endpoint
  rw [f.event] at image
  exact ⟨tr,out,run,n,reloaded,image⟩

theorem socket_flag (x : BitVec 16) (ready : x ≠ 0) (flag : t.readReg64 (.gpr 22) = x.zeroExtend 64) :
    t.readReg .W32 (.gpr 22) ≠ 0 := by
  intro zero
  change ((t.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 = 0#64 at zero
  rw [flag] at zero
  have low := congrArg (BitVec.truncate 16) zero
  apply ready
  simpa [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le] using low

end Timer

end Discv5.ShellReceive.MacOS.ARM64
