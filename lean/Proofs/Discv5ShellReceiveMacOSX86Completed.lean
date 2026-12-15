import Proofs.Discv5ShellReceiveMacOSX86NativeExchange

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

theorem verify_pair (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (r : Receipt i c due) (poll : PairPollResult due c.value.toNat)
    (out : PairOutput poll) (terminal : Terminal poll) (udp : Datagram i.req) :
    Verified (i := i) (c := c) (.pair due mode r poll out terminal udp) := by
  have idle (p : PairPollResult due c.value.toNat) (res : PairOutput p) (last : Terminal p)
      (event : Event) (done : IdleResult p event) :
      Verified (i := i) (c := c) (.pair due mode r p res last udp) := by
    obtain ⟨tr,t,path,n,clock,frame,image,ref,armed,retained,d,valid,closed,_⟩ :=
      timer_idle g.entry g.targets g.set.toCleanupTargets mode i.old r.abi r.valid r.loc r.fresh
        g.socket r.result r.ok res done
    refine ⟨tr,t,event,?_,?_,finalize g (by omega) clock frame image ref,
      ⟨⟨armed,d,valid⟩,retained,closed⟩⟩
    · cases done <;> exact path
    · cases done <;> rfl
  cases poll with
  | pending | canceled => cases out.low
  | unreliableQueue => cases terminal
  | error err ok => exact idle _ out terminal _ (.error err ok)
  | elapsed tick ordered activated => exact idle _ out terminal _ (.elapsed tick ordered activated)
  | socket flags queue ready =>
    obtain ⟨tr,t,path,n,clock,frame,image,ref,armed,retained,d,valid,closed,_⟩ :=
      pair_datagram g.entry g.targets g.set.toCleanupTargets mode i.old r.abi r.valid r.loc r.fresh
        g.socket r.result r.ok out g.sender udp.abi udp.reply udp.copy
    exact ⟨tr,t,received .macos i.req udp.reply.reply,path,rfl,
      finalize g (by omega) clock frame image ref,⟨⟨armed,d,valid⟩,retained,closed⟩⟩

theorem verify_selected (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (r : Retry i c due) (a : Allocation i.s i.process r.q i.owners)
    (selection : SelectCompletion due c.value.toNat) (out : SelectOutput selection)
    (udp : Datagram i.req) :
    Verified (i := i) (c := c) (.selected due mode r a selection out udp) := by
  have idle (p : SelectCompletion due c.value.toNat) (res : SelectOutput p)
      (event : Event) (done : SelectIdleResult p event) :
      Verified (i := i) (c := c) (.selected due mode r a p res udp) := by
    obtain ⟨tr,t,path,n,clock,frame,image,ref,armed,d,valid,closed⟩ :=
      selected_idle (r.loans g) mode r.fallback a res done
    refine ⟨tr,t,event,?_,?_,finalize g (by omega) clock frame image ref,
      ⟨⟨armed,d,valid⟩,closed⟩⟩
    · cases done <;> exact path
    · cases done <;> rfl
  cases selection with
  | pending | canceled | allocationError => cases out.low
  | error err ok => exact idle _ out _ (.error err ok)
  | queue tick ordered activated => exact idle _ out _ (.elapsed tick ordered activated)
  | socket timer =>
    obtain ⟨tr,t,path,n,clock,frame,image,ref,armed,d,valid,closed⟩ :=
      selected_datagram (r.loans g) mode r.fallback a out g.sender udp.abi udp.reply udp.copy
    exact ⟨tr,t,received .macos i.req udp.reply.reply,path,rfl,
      finalize g n clock frame image ref,⟨⟨armed,d,valid⟩,closed⟩⟩

/-- The actual imported call results determine the return event, including simultaneous
socket and timer readiness. The same execution restores the caller's resource ownership. -/
theorem completed (g : Loans i) (r : Response i c) : Verified r := by
  cases r with
  | single mode poll out valid wait lookup udp =>
    have result : ∃ event, poll.finish i.req udp.reply.reply = .returned event := by
      cases poll with
      | pending | canceled => cases valid
      | _ => exact ⟨_,rfl⟩
    obtain ⟨event,finish⟩ := result
    obtain ⟨tr,t,path,n,clock,frame,image,ref,_⟩ :=
      completed_poll g.entry.start g.sender g.tls poll mode out valid udp.reply
        (fun _ _ _ => udp.copy) finish wait udp.abi lookup
    exact ⟨compact tr,t,event,⟨tr,rfl,path⟩,finish,
      finalize g (by rw [compact_length]; omega) clock frame image ref,g.socket⟩
  | noQueue due mode abi output failed =>
    obtain ⟨tr,t,path,n,clock,frame,image,ref,_,enter,leave⟩ :=
      allocation_failure g.entry mode i.old abi output failed i.table
        (UInt64.ofBitVec (i.s.mem.readSize .q (i.process.thread+8)))
    exact ⟨tr,t,nativeIdle output.errno,path,rfl,
      finalize g (by omega) clock frame image ref,⟨enter,leave⟩⟩
  | registration due mode q abi reg out err failed =>
    obtain ⟨tr,t,path,n,clock,frame,image,ref,_,opened,retained,aborted,detached,_⟩ :=
      registration_failure g.entry g.targets g.set.toCleanupTargets mode i.old abi q.valid q.loc
        q.fresh g.socket out failed
    exact ⟨tr,t,nativeIdle err,path,rfl,
      finalize g (by omega) clock frame image ref,⟨opened,retained,aborted,detached⟩⟩
  | pair _ mode r poll out last udp => exact verify_pair g mode r poll out last udp
  | noSet _ mode r err ok =>
    obtain ⟨tr,t,path,n,clock,frame,image,ref,_,armed,d,valid,closed⟩ :=
      no_buffer (r.loans g) mode r.fallback err ok i.owners
    exact ⟨tr,t,nativeIdle err,path,rfl,
      finalize g (by omega) clock frame image ref,⟨⟨armed,d,valid⟩,closed⟩⟩
  | selected _ mode r a sel out udp => exact verify_selected g mode r a sel out udp

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
