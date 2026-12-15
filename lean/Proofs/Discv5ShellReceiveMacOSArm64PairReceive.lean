import Proofs.Discv5ShellReceiveMacOSArm64PairReady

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

def TimedReceive (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (q : Queue) (abi : TimerABI)
    (r : QueueOutput) (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (wait : ABICompletion) (p : PairPollResult due samples.origin) (response : PairOutput p)
    (receive : ABICompletion) (reply : NativeReceive req) (tr : Trace) (out : State) :=
  ∃ front release tail z v, tr.timed = front ++ release ++ tail ∧
    ThroughPoll s api exports process samples due old abi r reg result wait p response ⟨tr.start,front⟩ z ∧
    ToDatagram (context s exports process) z old q abi.release release v ∧
    DatagramReplay s.pc (s.readReg64 .lr) v exports process receive abi.lookup reply tail out

theorem timer_receive (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process) (ep : EndpointLayout s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) (wait : ABICompletion)
    (x y : BitVec 16) (ready : x ≠ 0)
    (response : PairOutput (PairPollResult.socket (due := due) (origin := samples.origin) x y ready))
    (receive : ABICompletion) (reply : NativeReceive req) (copy : NativeCopy reply) :
    let event := received .macos req reply.reply
    ∃ trace out, TimedReceive s api exports process samples due old q abi r reg result wait
      (.socket x y ready) response receive reply trace out ∧
      trace.length ≤ 256 ∧ ReturnedFrame s out ∧ EventImage out.mem (s.readReg64 .x2) event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed old table q due ∧
      Owns table req.socket := by
  obtain ⟨start,z,run,n,saved,active,grant,memory,route,_,resource,retained,_⟩ :=
    through_poll e armed table layout frame b apart fresh owner old abi r opened reg result receipt wait
      (.socket x y ready) response
  obtain ⟨middle,v,path,k,spills,atReceive⟩ := release_ready e layout active route.1 grant memory
    (run.raw layout) (socket_flag x ready route.2) abi.release
  obtain ⟨tail,out,datagram,m,restored,image⟩ := timed_datagram e b ep atReceive receive abi.lookup reply copy
  have nonzero : UInt16.ofBitVec x ≠ 0 := fun eq => ready (congrArg UInt16.toBitVec eq)
  have done : Completion req (samples.wait s) samples.origin (received .macos req reply.reply) :=
    .socket (UInt16.ofBitVec x) nonzero reply.reply reply.accepted
  refine ⟨⟨start.start,start.timed ++ middle ++ tail⟩,out,
    ⟨start.timed,middle,tail,z,v,rfl,run,path,datagram⟩,?_,
    Now.restored_entry (saved_trans saved spills) restored,image,done,?_,resource,retained,
    ⟨.exitPoll ..,detached old fresh⟩,owner⟩
  · simp only [Trace.length,List.length_append] at *
    omega
  · intro empty
    rw [empty] at done
    exact zero_idle_has_clock_evidence samples.ordered done

end Timer

end Discv5.ShellReceive.MacOS.ARM64
