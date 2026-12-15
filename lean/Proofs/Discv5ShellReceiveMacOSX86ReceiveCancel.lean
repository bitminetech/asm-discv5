import Proofs.Discv5ShellReceiveMacOSX86PollRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellReceive (ReceiveRequest)

def ReceivePrefix (s t : Cpu) (exports : String → Val) (req : ReceiveRequest)
    (trace : List Access) (api : Cpu) : Prop :=
  let stub := beforeReceiveStub (datagramCall t)
  ∃ front, Segment s.rip (continuation s) t front stub ∧
    ImportedExec s.rip receiveImport stub (stubTrace stub receiveImport) api ∧
    api.rip = exports "_recvfrom" ∧ ReceiveArguments s t api req ∧
    trace = front ++ stubTrace stub receiveImport

theorem receive_prefix {s t : Cpu} {exports : String → Val} {process : ProcessView}
    {req : ReceiveRequest} (e : DatagramEntry s t process exports req) :
    ∃ trace api, ReceivePrefix s t exports req trace api ∧ trace.length = 9 ∧ api.ms = none := by
  obtain ⟨front,setup,n,pc,live,_,_,_,loans,args,_,_,_⟩ := receive_arguments_at_entry e
  let u := datagramCall t
  have present : receiveImport ∈ intelImages := List.getElem_mem (by decide : 16 < intelImages.length)
  have away : u.rip ≠ continuation s := by
    change (datagramCall t).rip ≠ _
    rw [pc, show s.rip + 783 = pcAt s.rip 153 by
      rw [pcAt, show offset 153 = 783 by decide +kernel]; rfl]
    apply loans.outside
  obtain ⟨call,enter,name,active,_⟩ :=
    invocation_transfer (s := u) present loans.stable.image loans.stable.imports loans.target
      loans.imports pc live away
  exact ⟨_,_,⟨_,setup.append call,enter,name,args,rfl⟩,by simp [stubTrace,n],active⟩

theorem cancel_after_poll {s v : Cpu} {exports : String → Val} {process : ProcessView}
    {mode : WaitPlan} {req : ReceiveRequest}
    (space : PollSpace s process) (layout : RequestLayout s req)
    (entry : PollEntry s v exports mode) (volatile : NativeVolatile)
    (flags : UInt16) (ready : flags ≠ 0) (returned : Return)
    (native : PollResponse (.ready (plan := mode) flags ready) process v.regs.rsp
      (pollAt exports v) returned) :
    let u := afterPoll exports v volatile returned
    ∃ branch tail api, Segment s.rip (continuation s) u branch (pollBranch u) ∧
      ReceivePrefix s (pollBranch u) exports req tail api ∧
      branch.length + tail.length ≤ 13 ∧ api.ms = none := by
  obtain ⟨front, run, k, post, target, memory⟩ :=
    poll_response_segment volatile entry.state space.call.outside entry.loans native
      (by rw [entry.state.stack]; exact space.native) space.receive.landing space.receive.idle
  have state := post_context entry.state post entry.loans native memory space.socket
  let t := pollBranch (afterPoll exports v volatile returned)
  have fd : receiveFD t = req.socket.descriptor.toUInt32 := by
    unfold t
    rw [receiveFD, state.descriptor]; exact layout.socket
  have e : DatagramEntry s t process exports req :=
    ⟨(state.receive_loans space.receive).1, target, state.live, state.event,
      fd, layout.size, layout.addressSize⟩
  obtain ⟨tail,api,call,m,active⟩ := receive_prefix e
  exact ⟨front,tail,api,run,call,by omega,active⟩

end Discv5.ShellReceive.MacOS.X86_64
