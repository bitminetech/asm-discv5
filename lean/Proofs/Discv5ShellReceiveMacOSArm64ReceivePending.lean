import Proofs.Discv5ShellReceiveMacOSArm64SelectPending
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveCancel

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


/-- Socket priority leads to a fresh cancellation point only after the
private queue and any bitmap have already been released. -/
structure Receiving (s v : State) (exports : String → Address) (process : ProcessView)
    (req : ReceiveRequest) (tail : List Observation) (t : State) : Prop where
  entry : DatagramEntry s.pc (s.readReg64 .lr) v exports process req
  transfer : ReceivePrefix s.pc (s.readReg64 .lr) exports v tail t
  active : t.status = .Running
  sp : t.sp = savedBase s
  writes : t.mem = v.mem.write32 (savedBase s + 192) 128
  args : request (.common .receive) t =
    .common (.datagram req.socket.descriptor.toUInt32 (s.readReg64 .x2 + 56) 1280 128
      (savedBase s + 64) (savedBase s + 192))

theorem receiving {allowed : Address → Prop} (e : WaitLoans s api exports process)
    (b : Buffers s process req) (frame : ReadyFrameFor s u exports process allowed)
    (fixed : ∀ i < 8, ¬allowed (s.readReg64 .x0 + BitVec.ofNat 64 i)) :
    ∃ tail t, Receiving s u exports process req tail t ∧ tail.length = 12 := by
  have entry := datagram_grant e b frame fixed
  obtain ⟨t,tail,run,n,stack,live,mem,_⟩ := receive_prefix entry.loans entry.live entry.pc entry.slide
  rw [frame.stack] at mem
  refine ⟨tail,t,⟨entry,run,live,stack.trans frame.stack,mem,?_⟩,n⟩
  obtain ⟨_,_,_,_,_,_,args⟩ := run
  rwa [entry.fd,frame.stack,frame.event] at args

def SelectedReceiving (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (req : ReceiveRequest) (p : Address) (f : Fallback samples due q)
    (timer : Bool) (response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)) (trace : Trace) (t : State) :=
  ∃ front release tail v w, trace.timed = front ++ release ++ tail ∧
    ThroughSelect s api exports process req p f (.socket timer) response ⟨trace.start,front⟩ v ∧
    HeapToDatagram (context s exports process) v f.old q p f.free f.abi.release release w ∧
    Receiving s w exports process req tail t

theorem selected_receiving (e : SelectLoans s api exports process req table q p)
    (sep : SetSeparate s p req q) (armed : samples.wait s = .timer due) (f : Fallback samples due q)
    (timer : Bool) (response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)) :
    ∃ tr t, SelectedReceiving s api exports process req p f timer response tr t ∧
      tr.length ≤ 240 ∧ Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧ table q.fd = none := by
  obtain ⟨start,v,run,k,_,active,space,route,_,resource,retained⟩ :=
    through_select e armed f (.socket timer) response
  obtain ⟨middle,w,path,j,_,ready⟩ := heap_ready e run active route.1 space route.2
  obtain ⟨tail,t,call,l⟩ := receiving e.entry.wait e.buffers ready
    (fun i hi hit => hit.elim (e.buffers.context i hi) (sep.context i hi))
  refine ⟨⟨start.start,start.timed ++ middle ++ tail⟩,t,
    ⟨start.timed,middle,tail,v,w,rfl,run,path,call⟩,?_,resource,retained,
    ⟨.exitPoll ..,detached f.old e.fresh⟩,e.owner,e.fresh.free⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
