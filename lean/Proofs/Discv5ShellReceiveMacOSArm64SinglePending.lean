import Proofs.Discv5ShellReceiveMacOSArm64PairReceiving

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


structure AtSingle (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (req : ReceiveRequest) (tr : Trace)
    (u v : State) : Prop where
  start : StartRun s api exports samples tr.start u
  atWait : AtWait s u samples
  space : PollSpace s.pc (s.readReg64 .lr) exports u process
  run : PollPrefix s.pc (s.readReg64 .lr) exports u (samples.wait s) tr.timed v
  call : PollBoundary s.pc (s.readReg64 .lr) exports u v process
  descriptor : v.mem.read32 (savedBase s+200) = readFD req
  events : v.mem.read32 (savedBase s+204) = 1

theorem single_prefix (e : WaitLoans s api exports process) (b : Buffers s process req)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite) :
    ∃ tr u v, AtSingle s api exports process samples req tr u v ∧ tr.length ≤ 78 := by
  obtain ⟨front,u,start,n,target,live,space,saved,ctx,due,event,writes⟩ := start_run e samples
  have h : AtWait s u samples := ⟨saved,ctx,due,event,writes⟩
  obtain ⟨v,tail,run,k,link,active,stack,args,frame,mem⟩ :=
    poll_prefix space.input space.record space.slide live target single
  have fd : pollSocket u = s.mem.read64 (s.readReg64 .x0) := by
    unfold pollSocket
    rw [ctx]
    exact same_word fun i hi => (wait_changes process h).cells _ (b.context i hi)
  have sp : u.sp = savedBase s := saved.1
  refine ⟨⟨front,tail⟩,u,v,⟨start,h,space,run,⟨link,active,stack,args,frame,mem⟩,?_,?_⟩,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,word,_⟩ := run
    rw [sp,fd] at word
    exact word.trans (congrArg UInt32.toBitVec b.fd)
  · obtain ⟨_,_,_,_,_,_,_,_,_,events⟩ := run
    rwa [sp] at events
  · simp only [Trace.length]; omega

def SingleReceiving (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (req : ReceiveRequest)
    (flags : UInt16) (ready : flags ≠ 0) (out : PollOutput) (abi : ABICompletion)
    (tr : Trace) (t : State) :=
  let poll := SocketPoll.ready (plan := samples.wait s) flags ready
  ∃ front mid tail u v w, tr.timed = front ++ mid ++ tail ∧
    AtSingle s api exports process samples req ⟨tr.start,front⟩ u v ∧
    PollReply poll process v (out.apply process v) ∧
    w = afterPoll s.pc v poll abi (out.apply process v) ∧
    Segment s.pc (s.readReg64 .lr) (resume v abi (out.apply process v)) mid w ∧
    Receiving s w exports process req tail t

theorem single_receiving (e : WaitLoans s api exports process) (b : Buffers s process req)
    (tls : ∀ i < 272, Apart (savedBase s + BitVec.ofNat 64 i) process.errnoAddress 4)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (flags : UInt16) (ready : flags ≠ 0) (out : PollOutput)
    (ok : out.Matches (.ready (plan := samples.wait s) flags ready)) (abi : ABICompletion) :
    ∃ tr t, SingleReceiving s api exports process samples req flags ready out abi tr t ∧
      tr.length ≤ 92 := by
  obtain ⟨front,u,v,h,n⟩ := single_prefix e b single
  have apart (i : Nat) (hi : i < 2) :
      Apart (v.sp + 206 + BitVec.ofNat 64 i) process.errnoAddress 4 := by
    have sp : u.sp = savedBase s := h.atWait.saved.1
    rw [h.call.stack,sp,BitVec.add_assoc]
    have a := tls (206+i) (by omega)
    rw [BitVec.ofNat_add] at a
    exact a
  have response := copied_poll process v ok apart
  obtain ⟨mid,j,branch,_⟩ := poll_continuation abi h.space h.call response
  have frame := ready_frame abi h.atWait h.space h.call response rfl
  obtain ⟨tail,t,call,k⟩ := receiving e b frame b.context
  refine ⟨⟨front.start,front.timed ++ mid ++ tail⟩,t,
    ⟨front.timed,mid,tail,u,v,_,rfl,h,response,rfl,branch,call⟩,?_⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
