import Proofs.Discv5ShellReceiveMacOSArm64PollFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

structure PollSpace (base stop : Address) (exports : String → Address)
    (s : State) (process : ProcessView) : Prop where
  input : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) s.mem
  record : RecordLoans base s
  err : WritableSpan base process.errnoAddress 4
  errSaved : ∀ j < 64, Apart (s.sp + BitVec.ofNat 64 j) process.errnoAddress 4
  event : EventApart s
  slide : (base - Linked.base) &&& 0xfff#64 = 0

structure PollBoundary (base stop : Address) (exports : String → Address)
    (s api : State) (process : ProcessView) : Prop where
  link : api.readReg64 .lr = sitePC base 176
  active : api.status = .Running
  stack : api.sp = s.sp
  args : Kept s api
  frame : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) api.mem
  memory : api.mem = (s.mem.write32 (s.sp + 200) ((pollSocket s).truncate 32)).write32 (s.sp + 204) 1

def afterPoll {mode : WaitPlan} (base : Address) (api : State) (poll : SocketPoll mode)
    (abi : ABICompletion) (r : ServiceReturn) : State :=
  (resume api abi r).setPC (sitePC base (pollDest poll))

theorem poll_continuation {base stop : Address} {s api : State} {exports : String → Address}
    {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView}
    {r : ServiceReturn} (abi : ABICompletion)
    (h : PollSpace base stop exports s process) (call : PollBoundary base stop exports s api process)
    (result : PollReply poll process api r) :
    let t := afterPoll base api poll abi r
    ∃ tr, tr.length ≤ 2 ∧ Segment base stop (resume api abi r) tr t ∧
      t.status = .Running ∧ SavedFrame s t ∧ Kept s t ∧
      ErrorLoans base stop exports process t.sp (t.readReg64 (.gpr 21)) t.mem ∧
      EventApart t ∧ t.spAligned = true := by
  have frame : ErrorLoans base stop exports process api.sp (s.readReg64 (.gpr 21)) api.mem := by
    rw [call.stack]; exact call.frame
  have bits : WritableSpan base (api.sp + 206) 2 := by
    rw [call.stack]
    have sub := h.record.space.subspan 6 2 (by decide)
    rw [BitVec.add_assoc] at sub
    exact sub
  obtain ⟨mapped,_⟩ := response_frame frame result bits h.err
  obtain ⟨trace,n,run,active,memory,sp,kept⟩ :=
    response_test result abi mapped.idle.image call.active h.input.idle.outside call.link
  let t := afterPoll base api poll abi r
  have stack : t.sp = s.sp := sp.trans call.stack
  have args : Kept s t := call.args.trans kept
  have event : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := args.event
  have saved := poll_spills h.errSaved call.stack call.memory result stack memory
  refine ⟨trace,n,run,active,saved,args,?_,?_,?_⟩
  · change ErrorLoans base stop exports process t.sp (t.readReg64 (.gpr 21)) t.mem
    change t.mem = r.memory at memory
    rw [event,memory,stack,← call.stack]; exact mapped
  · change EventApart t
    unfold EventApart
    rw [event,stack]; exact h.event
  · change t.spAligned = true
    unfold State.spAligned
    rw [stack]; exact h.record.aligned

end Discv5.ShellReceive.MacOS.ARM64
