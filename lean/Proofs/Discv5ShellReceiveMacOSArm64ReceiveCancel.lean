import Proofs.Discv5ShellReceiveMacOSArm64SingleWait

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)

/-- The cancellation handoff ends at the native boundary. There is no
return through the ordinary receive or error epilogue in this case. -/
def ReceivePrefix (base stop : Address) (exports : String → Address) (s : State)
    (trace : List Observation) (api : State) : Prop :=
  let v := datagramState s 8
  ∃ front stub, trace = front ++ stub ∧ Segment base stop s front (beforeReceiveStub base v) ∧
    ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base v) stub api ∧
    api.pc = exports "_recvfrom" ∧ request (.common .receive) api =
      .common (.datagram (receiveFD s) (s.readReg64 (.gpr 21) + 56) 1280 128
        (s.sp + 64) (s.sp + 192))

theorem receive_prefix {base stop : Address} {s : State} {exports : String → Address}
    {process : ProcessView}
    (loans : ReceiveLoans base stop exports process s)
    (live : s.status = .Running) (pc : s.pc = sitePC base 180)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0) :
    ∃ api trace, ReceivePrefix base stop exports s trace api ∧ trace.length = 12 ∧
      api.sp = s.sp ∧ api.status = .Running ∧
      api.mem = s.mem.write32 (s.sp + 192) 128 ∧ Kept s api := by
  let v := datagramState s 8
  obtain ⟨setup,run,n,atCall,active,sp,_,before,_,arguments⟩ := receive_setup loans live pc
  have present : receiveImport ∈ armImages := List.getElem_mem (by decide : 18 < armImages.length)
  have away : v.pc ≠ stop := atCall ▸ before.idle.outside ⟨188,by decide⟩
  obtain ⟨stub,call,transfer,m,target,stack,memory,running,_⟩ :=
    invocation_transfer (s := v) present before.idle.image before.imports slide atCall active away
  refine ⟨_,_,⟨_,stub,rfl,run.append call,transfer,target,arguments⟩,?_,stack.trans sp,
    running.trans active,memory,⟨rfl,rfl,rfl⟩⟩
  simp [n,m]

def CancelAfterPoll (base stop : Address) (exports : String → Address) (s : State)
    (process : ProcessView) {mode : WaitPlan} (poll : SocketPoll mode)
    (abi : ABICompletion) (trace : List Observation) (api : State) : Prop :=
  ∃ pollAPI front r branch tail, trace = front ++ branch ++ tail ∧
    PollPrefix base stop exports s mode front pollAPI ∧ PollReply poll process pollAPI r ∧
    Segment base stop (resume pollAPI abi r) branch (afterPoll base pollAPI poll abi r) ∧
    ReceivePrefix base stop exports (afterPoll base pollAPI poll abi r) tail api

theorem cancel_after_poll {base stop : Address} {s : State} {exports : String → Address}
    {process : ProcessView} (mode : WaitPlan) (flags : UInt16) (ready : flags ≠ 0)
    (abi : ABICompletion) (h : PollSpace base stop exports s process)
    (live : s.status = .Running) (target : WaitTarget base s mode)
    (single : mode = .immediate ∨ mode = .infinite)
    (response : ∀ api, PollBoundary base stop exports s api process →
      ∃ r, PollReply (.ready (plan := mode) flags ready) process api r ∧
        ReceiveLoans base stop exports process
          (afterPoll base api (.ready (plan := mode) flags ready) abi r)) :
    ∃ trace api, CancelAfterPoll base stop exports s process
        (.ready (plan := mode) flags ready) abi trace api ∧
      trace.length ≤ 26 ∧ api.status = .Running ∧ api.sp = s.sp ∧ Kept s api := by
  obtain ⟨u,front,prefixRun,n,link,active,sp,args,frame,memory⟩ :=
    poll_prefix h.input h.record h.slide live target single
  have call : PollBoundary base stop exports s u process := ⟨link,active,sp,args,frame,memory⟩
  obtain ⟨r,result,loans⟩ := response u call
  obtain ⟨tr,m,branch,running,saved,kept,_,_,_⟩ := poll_continuation abi h call result
  obtain ⟨api,tail,run,k,stack,up,_,endArgs⟩ := receive_prefix loans running rfl h.slide
  refine ⟨_,api,⟨u,front,r,tr,tail,rfl,prefixRun,result,branch,run⟩,?_,
    up,stack.trans saved.1,kept.trans endArgs⟩
  rw [List.length_append,List.length_append]
  omega

end Discv5.ShellReceive.MacOS.ARM64
