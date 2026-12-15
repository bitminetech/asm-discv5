import Proofs.Discv5ShellReceiveMacOSArm64SelectedReady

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

open Discv5.ShellReceive (received)

def SelectedReceive (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (p : Address) (f : Fallback samples due q)
    (timer : Bool) (response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer))
    (receive : ABICompletion) (reply : NativeReceive req) (trace : Trace) (t : State) :=
  ∃ front release tail v w, trace.timed = front ++ release ++ tail ∧
    ThroughSelect s api exports process req p f (.socket timer) response ⟨trace.start,front⟩ v ∧
    HeapToDatagram (context s exports process) v f.old q p f.free f.abi.release release w ∧
    DatagramReplay s.pc (s.readReg64 .lr) w exports process receive f.abi.lookup reply tail t

theorem timer_selected_receive (e : SelectLoans s api exports process req table q p)
    (ep : EndpointLayout s process) (sep : SetSeparate s p req q)
    (armed : samples.wait s = .timer due) (f : Fallback samples due q)
    (timer : Bool) (response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer))
    (receive : ABICompletion) (reply : NativeReceive req) (copy : NativeCopy reply) :
    let event := received .macos req reply.reply
    ∃ trace t, SelectedReceive s api exports process p f timer response receive reply trace t ∧
      trace.length ≤ 318 ∧ ReturnedFrame s t ∧ EventImage t.mem (s.readReg64 .x2) event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed f.old table q due ∧
      Owns table req.socket := by
  obtain ⟨start,v,run,k,saved,active,space,route,_,resource,retained⟩ :=
    through_select e armed f (.socket timer) response
  obtain ⟨middle,w,path,j,spills,ready⟩ := heap_ready e run active route.1 space route.2
  obtain ⟨tail,t,datagram,l,restored,image⟩ :=
    selected_datagram e ep sep ready receive f.abi.lookup reply copy
  have done : Completion req (samples.wait s) samples.origin (received .macos req reply.reply) :=
    .selectedSocket due armed reply.reply reply.accepted
  refine ⟨⟨start.start,start.timed ++ middle ++ tail⟩,t,
    ⟨start.timed,middle,tail,v,w,rfl,run,path,datagram⟩,?_,
    Now.restored_entry (saved_trans saved spills) restored,image,done,?_,resource,retained,
    ⟨.exitPoll ..,detached f.old e.fresh⟩,e.owner⟩
  · simp only [Trace.length,List.length_append] at *
    omega
  · intro empty
    rw [empty] at done
    exact zero_idle_has_clock_evidence samples.ordered done

end Timer

end Discv5.ShellReceive.MacOS.ARM64
