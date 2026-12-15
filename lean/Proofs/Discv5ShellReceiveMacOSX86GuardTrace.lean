import Proofs.Discv5ShellReceiveMacOSX86DeadlineTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)

def guardTrace (s : Cpu) :=
  deadlineTrace s ++ horizonTrace s.rip ++
    if maxMillisecond.toNat < (deadlineValue s).toNat then [] else compareTrace s.rip

theorem guard_trace (post : ClockResult s exports c u) (outside : ReturnOutside s)
    (infinite : canonical (s.rip + 677) = true) (immediate : canonical (s.rip + 684) = true) :
    ∃ t, Segment s.rip (continuation s) u (guardTrace s) t ∧ Decision s exports c t := by
  obtain ⟨before,n,load,start,pc,sample,deadline,max⟩ := deadline_inputs post outside
  let v := deadlineInputs u
  let w := afterHorizon s.rip v
  obtain ⟨first,k,guard,saved⟩ := guard_horizon start outside pc infinite
  have lead := load.append guard
  rw [deadline_trace post load n,horizon_trace start.live pc guard k] at lead
  have jump : w.rip = if maxMillisecond.toNat < (deadlineValue s).toNat
      then s.rip + 677 else s.rip + 54 := by
    change (if decide (v.regs.rcx.toNat < v.regs.rdx.toNat) then _ else _) = _
    simp only [show v.regs.rcx = _ from max,show v.regs.rdx = _ from deadline,decide_eq_true_eq]
  have same : waitPlan s c = deadlinePlan u.regs.rax (deadlineValue s) := post.decision.symm
  rw [deadlinePlan] at same
  unfold guardTrace
  by_cases large : maxMillisecond.toNat < (deadlineValue s).toNat
  · rw [if_pos large] at jump same ⊢
    rw [List.append_nil]
    refine ⟨w,lead,saved,post.unchanged,?_,deadline,sample.trans post.sample,?_⟩
    · rw [same]; exact jump
    · intro due eq; rw [same] at eq; contradiction
  rw [if_neg large] at jump same ⊢
  obtain ⟨last,m,step,held⟩ := guard_deadline saved outside jump immediate
  rw [compare_trace saved.live jump step m] at step
  let t := afterDeadline s.rip w
  have dx : w.regs.rdx = deadlineValue s := deadline
  have ax : w.regs.rax = u.regs.rax := sample
  refine ⟨t, lead.append step, held, post.unchanged, ?_, dx, ax.trans post.sample, ?_⟩
  · rw [same]
    change (if decide (w.regs.rdx.toNat ≤ w.regs.rax.toNat) then s.rip + 684 else s.rip + 63) = _
    rw [dx, ax]
    by_cases ready : (deadlineValue s).toNat ≤ u.regs.rax.toNat <;> simp [ready, waitPC]
  · intro due eq
    rw [same] at eq
    split at eq
    · contradiction
    · exact (congrArg (fun a : Val => (a * 1000000).toNat) dx).trans (MacOSWait.WaitPlan.timer.inj eq)

namespace Timer

def Starts (s : Cpu) (api : Val) (c : ClockReply) (tr : Trace) (xs : List Access) (v : Cpu) :=
  ∃ x, Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) tr.clock x ∧
    LinkedRun s.rip (continuation s) x xs v

theorem Execution.guard {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}
    (h : Execution s exports api c tr actions t) (e : SingleEntry s exports p api rights req)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip) :
    ∃ v rest, tr.body = guardTrace s ++ rest ∧ Decision s exports c v ∧
      Starts s api c tr (guardTrace s) v ∧ Replay s.rip (continuation s) exports v rest actions t := by
  obtain ⟨_,_,clock,body⟩ := h
  obtain ⟨_,_,_,_,_,now,_,_,post⟩ := clock_run e.entry api rights c (Clock.clock_entry e.entry e.clock)
  obtain ⟨rfl,_⟩ := clock.1.unique now clock.2 post.next
  obtain ⟨v,run,decision⟩ := guard_trace post e.entry.outside e.infinite e.immediate
  obtain ⟨rest,eq,tail⟩ := Series.localPrefix (replay_rules layout) body last.outside run.block
  exact ⟨v,rest,eq,decision,⟨_,clock,run.block⟩,tail⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
