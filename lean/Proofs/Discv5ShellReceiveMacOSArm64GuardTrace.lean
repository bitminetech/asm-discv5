import Proofs.Discv5ShellReceiveMacOSArm64DeadlineTrace

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)
open Now (childState)

def guardTrace (s : State) : List Observation :=
  [⟨sitePC s.pc 9,none,none⟩,
   ⟨sitePC s.pc 9+4,some (s.readReg64 .x1,8),none⟩,
   ⟨sitePC s.pc 9+4+4,none,none⟩,⟨sitePC s.pc 12,none,none⟩]

namespace Timer

def Starts (s : State) (api : Address) (samples : ClockSamples) (tr : Trace)
    (xs : List Observation) (v : State) :=
  ∃ x, Discv5.ShellNow.ARM64.System.Returned .macos (LocalCall.now.target s.pc) api
    (LocalCall.now.link s.pc) samples.first (childState s) tr.start.clock x ∧
    LinkedRun s.pc (s.readReg64 .lr) x xs v

theorem Execution.guard {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}
    (h : Execution s exports api samples tr actions t) (e : WaitLoans s api exports process)
    (layout : ExportLayout s.pc exports) (last : ExternalPC s.pc t.pc) :
    ∃ v rest, tr.body = guardTrace s ++ rest ∧
      ScaleLoans s.pc (s.readReg64 .lr) (s.readReg64 .x2) exports process v ∧
      v.pc = sitePC s.pc 9 ∧ v.status = .Running ∧ v.sp = savedBase s ∧ v.mem = Now.afterSaves s ∧
      v.readReg64 (.gpr 20) = s.readReg64 .x1 ∧
      Starts s api samples tr (guardTrace s) (beforeTimebase s.pc (timebaseArgs v)) ∧
      Replay s.pc (s.readReg64 .lr) exports (beforeTimebase s.pc (timebaseArgs v)) rest actions t := by
  obtain ⟨_,_,clockRun,body⟩ := h
  have entry := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨v,path,clock,first,n,invoke,_,bound,pc,live,stack,now,ctx,due,event,frame,_⟩ :=
    Now.clock_entry samples.first e.ordinary.idle.image e.save
      (Discv5.Bucket.ARM64.sp_aligned e.clock.aligned) e.frame e.live e.ordinary.idle.outside entry
  have memory := Now.returned_memory entry invoke
  obtain ⟨loans,poll,deadlineEq,_⟩ := after_clock_loans e stack memory ctx due event
  rw [(clockRun.unique invoke).1] at body clockRun
  have outside := loans.frame.idle.outside
  obtain ⟨pre,three,args,atCall,active,arg,_⟩ :=
    timebase_args loans.frame.idle.image live pc loans.deadline outside
  have away : (timebaseArgs v).pc ≠ s.readReg64 .lr := atCall ▸ outside ⟨12,by decide⟩
  obtain ⟨_,call,_⟩ := timebase_call (s := timebaseArgs v) samples.params samples.scale
    loans.frame.idle.image active atCall away loans.frame.imports loans.slide arg
  have lead := args.append call
  have trace : pre ++ [observe (invocationInstruction timebaseImport) (timebaseArgs v)] = guardTrace s := by
    rw [deadline_trace loans.frame.idle.image pc loans.deadline args three]
    change deadlineTrace v ++ [⟨(timebaseArgs v).pc,none,none⟩] = _
    rw [deadlineTrace,pc,due,atCall]
    rfl
  rw [trace] at lead
  obtain ⟨rest,eq,tail⟩ := Series.localPrefix (replay_rules layout) body last.outside lead.block
  exact ⟨v,rest,eq,loans,pc,live,stack,memory,due,⟨_,clockRun,lead.block⟩,tail⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
