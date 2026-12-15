import Proofs.Discv5ShellReceiveMacOSX86SenderStore
import Proofs.Discv5ShellReceiveMacOSX86PollRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry code inputRegion outputRegion returnSlot)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Baseline (Region)
open Discv5.ShellReceive (ReceiveRequest Datagram senderCapacity)

theorem sender_grants {s t : Cpu} {exports : String → Val} {process : ProcessView}
    {req : ReceiveRequest} {g : Grants}
    (ctx : Context s exports t) (site : t.rip = s.rip + 741)
    (space : ReceiveSpace s process) (layout : RequestLayout s req) (mapping : Sender.Layout s g)
    (volatile : NativeVolatile) (reply : NativeReceive req) (copy : NativeCopy reply) :
    SenderGrants t exports process volatile reply g := by
  obtain ⟨initial,permissions⟩ := ctx.receive_loans space
  obtain ⟨_,_,_,pc,live,sp,dest,_,h,_,_⟩ := receive_setup initial ctx.live site
  let u := datagramCall t
  let r := completedReceive exports process u volatile reply
  have api := receive_api_state (s := s) (u := u) (exports := exports) live pc h.target
  refine ⟨sender_receipt _ _ layout.addressSize (sender_copy _ t.regs.rsp ?_ ?_ copy),?_⟩
  · exact api.2.2.1.trans (receive_arguments t ctx.live).2.2.2.2.2.2.2.1
  · exact api.2.2.2.1.trans (receive_arguments t ctx.live).2.2.2.2.2.2.2.2.1
  intro packet transferred
  have away : u.rip ≠ continuation s := by rw [show u.rip = _ from pc]; exact h.outside 153
  have stable := receive_transfer_stable h live pc reply packet transferred layout.size
  obtain ⟨_,_,_,rpc,rsp,active,_,memory⟩ :=
    receive_native_segment h.stable.image h.stable.imports h.target h.imports pc live away process volatile reply
  have saved : Stable s exports r.mem := by
    rw [show r.mem = _ from memory, receive_success_copyout _ _ _ packet transferred]
    exact stable
  have ptr : r.regs.r12 = u.regs.r12 := api.2.2.2.2
  apply endpoint_grant (r := r) mapping rpc active (rsp.trans h.sp)
    (ptr.trans (dest.trans ctx.event)) permissions.child saved.endpoint
  rw [show r.regs.rsp = _ from rsp]
  exact fun i hi => (h.buffers.endpoint i hi).link

theorem poll_grants {s v : Cpu} {exports : String → Val} {process : ProcessView}
    {req : ReceiveRequest} {g : Grants} {mode : Discv5.ShellReceive.MacOSWait.WaitPlan}
    {poll : SocketPoll mode} (space : PollSpace s process)
    (layout : RequestLayout s req) (mapping : Sender.Layout s g)
    (choices : PollReplies) (reply : NativeReceive req)
    (entry : PollEntry s v exports mode) (returned : Return)
    (native : PollResponse poll process v.regs.rsp (pollAt exports v) returned)
    {flags nonzero} (ready : poll = .ready flags nonzero) (copy : NativeCopy reply) :
    SenderGrants (pollBranch (afterPoll exports v choices.poll returned))
      exports process choices.receive reply g := by
  obtain ⟨_,_,_,post,target,memory⟩ :=
    poll_response_segment choices.poll entry.state space.call.outside entry.loans native
      (by rw [entry.state.stack]; exact space.native) space.receive.landing space.receive.idle
  have state := post_context entry.state post entry.loans native memory space.socket
  rw [ready] at target
  exact sender_grants state target space.receive layout mapping choices.receive reply copy

end Discv5.ShellReceive.MacOS.X86_64
