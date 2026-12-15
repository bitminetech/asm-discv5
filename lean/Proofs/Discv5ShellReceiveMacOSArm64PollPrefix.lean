import Proofs.Discv5ShellReceiveMacOSArm64PollExit

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def PollPrefix (base stop : Address) (exports : String → Address) (s : State)
    (mode : WaitPlan) (trace : List Observation) (api : State) : Prop :=
  ∃ entered front stub, trace = front ++ stub ∧
    Segment base stop s front (beforePoll base entered) ∧
    ImportedExec base (base - Linked.base) pollImport (beforePoll base entered) stub api ∧
    api.pc = exports "_poll" ∧ request (.common .poll) api = pollRequest s.sp mode ∧
    api.mem.read32 (s.sp + 200) = (pollSocket s).truncate 32 ∧
    api.mem.read32 (s.sp + 204) = 1

theorem poll_prefix {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView} {mode : WaitPlan}
    (h : ErrorLoans base stop exports process s.sp event s.mem) (loans : RecordLoans base s)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0) (running : s.status = .Running)
    (target : WaitTarget base s mode) (single : mode = .immediate ∨ mode = .infinite) :
    ∃ api trace, PollPrefix base stop exports s mode trace api ∧ trace.length ≤ 12 ∧
      api.readReg64 .lr = sitePC base 176 ∧ api.status = .Running ∧ api.sp = s.sp ∧
      Kept s api ∧ ErrorLoans base stop exports process s.sp event api.mem ∧
      api.mem = (s.mem.write32 (s.sp + 200) ((pollSocket s).truncate 32)).write32 (s.sp + 204) 1 := by
  have outside := h.idle.outside
  obtain ⟨v,path,n,choice,next,timeout,live,stack,memory,args⟩ :=
    poll_choice h.idle.image running outside target single
  have ctx : v.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := args.socket
  have fd : pollSocket v = pollSocket s := by unfold pollSocket; rw [memory,ctx]
  have borrowed : ErrorLoans base stop exports process v.sp event v.mem := by rwa [stack,memory]
  have ready : RecordLoans base v := by
    constructor
    · rw [memory, ctx]; exact loans.read
    · rw [memory, stack]; exact loans.write
    · rw [stack]; exact loans.space
    · unfold State.spAligned; rw [stack]; exact loans.aligned
  obtain ⟨setup,m,prepare,pc,active,sp,kept,frame,ptr,count,arg,record,flags⟩ :=
    single_record borrowed ready next live
  let w := recordState v 6
  have away : w.pc ≠ stop := pc ▸ outside ⟨175,by decide⟩
  obtain ⟨stub,call,enter,l,name,requestEq,mem,st,ok,saved,link⟩ :=
    poll_native mode frame.idle.image active pc away frame.imports slide ptr count (arg.trans timeout)
  let api := atPoll base exports w
  have same : w.sp = s.sp := sp.trans stack
  change api.mem = w.mem at mem
  refine ⟨api,_,⟨w,_,stub,rfl,choice.append (prepare.append call),enter,name,?_,?_,?_⟩,
    ?_,link,ok,st.trans same,args.trans (kept.trans saved),?_,?_⟩
  · rw [← same]; exact requestEq
  · rw [mem,← stack,← fd]; exact record
  · rw [mem,← stack]; exact flags
  · simp only [List.length_append, List.length_cons, List.length_nil, l, m]; omega
  · rw [mem,← stack]; exact frame
  · rw [mem]
    change (v.mem.write32 (v.sp + 200) ((pollSocket v).truncate 32)).write32 (v.sp + 204) 1 = _
    rw [memory,stack,fd]

end Discv5.ShellReceive.MacOS.ARM64
