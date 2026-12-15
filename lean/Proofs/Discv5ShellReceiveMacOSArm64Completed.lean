import Proofs.Discv5ShellReceiveMacOSArm64SelectedExchange

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


theorem verify_pair (g : Grants i) (mode : samples.wait i.s = .timer due)
    (r : TimerReceipt i samples due) (poll : PairPollResult due samples.origin)
    (out : PairOutput poll) (terminal : Terminal poll) (udp : Datagram i.req) :
    Verified (i := i) (samples := samples) (.pair due mode r poll out terminal udp) := by
  have idle (p : PairPollResult due samples.origin) (res : PairOutput p) (last : Terminal p)
      (event : Event) (done : IdleResult p event) :
      Verified (i := i) (samples := samples) (.pair due mode r p res last udp) := by
    obtain ⟨tr,t,path,n,frame,image,reference,expiry,opened,retained,closed,owner⟩ :=
      timer_idle g.entry mode i.table r.layout g.frame g.buffers g.apart r.fresh g.socket i.old r.abi
        r.opened r.valid r.reg r.result r.receipt r.wait p res event done
    refine ⟨tr,t,event,?_,?_,⟨by omega,frame,image,reference,expiry,owner⟩,
      ⟨opened,retained,closed,r.fresh.free⟩⟩
    · cases done <;> exact path
    · cases done <;> rfl
  cases poll with
  | pending | canceled => cases out.low
  | unreliableQueue => cases terminal
  | error err ok => exact idle _ out terminal _ (.error err ok)
  | elapsed tick ordered activated => exact idle _ out terminal _ (.elapsed tick ordered activated)
  | socket flags queue ready =>
    obtain ⟨tr,t,path,n,frame,image,reference,expiry,opened,retained,closed,owner⟩ :=
      timer_receive g.entry mode i.table r.layout g.frame g.buffers g.apart g.endpoint r.fresh
        g.socket i.old r.abi r.opened r.valid r.reg r.result r.receipt r.wait flags queue ready
        out udp.abi udp.reply udp.copy
    exact ⟨tr,t,received .macos i.req udp.reply.reply,path,rfl,
      ⟨by omega,frame,image,reference,expiry,owner⟩,⟨opened,retained,closed,r.fresh.free⟩⟩

/-- Every completed interaction reaches the caller with exactly its reference
event. The same OS choices determine the wait mode, instruction path, returned
bytes, queue lifetime and evidence for a zero-error deadline indication. -/
theorem completed (g : Grants i) (r : Response i samples) : Verified r := by
  cases r with
  | single mode poll out valid wait lookup udp =>
    obtain ⟨tr,t,event,path,n,frame,image,finish,reference,expiry⟩ :=
      completed_poll g.entry.wait g.buffers g.endpoint g.entry.tls samples mode poll out valid
        udp.reply (fun _ => udp.copy) wait udp.abi lookup
    exact ⟨⟨tr.start,tr.tail⟩,t,event,path,finish,
      ⟨Nat.le_trans n (by decide),frame,image,reference,expiry,g.socket⟩,g.socket⟩
  | noQueue due mode abi output failed =>
    obtain ⟨tr,t,path,n,frame,image,reference,nonzero,closed⟩ :=
      allocation_failure g.entry mode i.old abi output failed i.req i.table
        (UInt64.ofBitVec (i.s.mem.read64 (i.process.thread+8)))
    exact ⟨tr,t,nativeIdle output.errno,path,rfl,
      ⟨by omega,frame,image,reference,fun eq => (nonzero eq).elim,g.socket⟩,closed⟩
  | registration due mode q reg out err failed =>
    obtain ⟨tr,t,path,n,frame,image,reference,nonzero,opened,retained,aborted,detached,owner⟩ :=
      registration_failure g.entry mode i.req i.table q.layout g.frame q.fresh g.socket i.old q.abi
        q.opened q.valid reg out failed
    exact ⟨tr,t,nativeIdle err,path,rfl,
      ⟨by omega,frame,image,reference,fun eq => (nonzero eq).elim,owner⟩,
      ⟨opened,retained,aborted,detached⟩⟩
  | pair _ mode r poll out last udp => exact verify_pair g mode r poll out last udp
  | noSet _ mode r err ok => exact verify_no_set g mode r err ok
  | selected _ mode r a sel out udp => exact verify_selected g mode r a sel out udp

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
