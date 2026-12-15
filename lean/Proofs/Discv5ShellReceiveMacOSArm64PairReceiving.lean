import Proofs.Discv5ShellReceiveMacOSArm64ReceivePending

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

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


def PairReceiving (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (q : Queue) (abi : TimerABI)
    (r : QueueOutput) (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (wait : ABICompletion) (p : PairPollResult due samples.origin) (response : PairOutput p)
    (req : ReceiveRequest) (tr : Trace) (t : State) :=
  ∃ front release tail z v, tr.timed = front ++ release ++ tail ∧
    ThroughPoll s api exports process samples due old abi r reg result wait p response ⟨tr.start,front⟩ z ∧
    ToDatagram (context s exports process) z old q abi.release release v ∧
    Receiving s v exports process req tail t

theorem pair_receiving (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) (wait : ABICompletion)
    (x y : BitVec 16) (ready : x ≠ 0)
    (response : PairOutput (PairPollResult.socket (due := due) (origin := samples.origin) x y ready)) :
    ∃ tr t, PairReceiving s api exports process samples due old q abi r reg result wait
      (.socket x y ready) response req tr t ∧ tr.length ≤ 178 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed old table q due ∧
      Owns table req.socket ∧ table q.fd = none := by
  obtain ⟨start,z,run,n,_,active,grant,memory,route,_,resource,retained,_⟩ :=
    through_poll e armed table layout frame b apart fresh owner old abi r opened reg result receipt wait
      (.socket x y ready) response
  obtain ⟨middle,v,path,k,_,atReceive⟩ := release_ready e layout active route.1 grant memory
    (run.raw layout) (socket_flag x ready route.2) abi.release
  obtain ⟨tail,t,call,m⟩ := receiving e.wait b atReceive b.context
  refine ⟨⟨start.start,start.timed ++ middle ++ tail⟩,t,
    ⟨start.timed,middle,tail,z,v,rfl,run,path,call⟩,?_,resource,retained,
    ⟨.exitPoll ..,detached old fresh⟩,owner,fresh.free⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
