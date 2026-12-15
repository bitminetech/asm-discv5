import Proofs.Discv5ShellReceiveMacOSX86CallAccess
import Proofs.Discv5ShellReceiveMacOSExternalSeries

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)
namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest} {due : Nat}

def disableTrace (s : Cpu) : List Access :=
  [⟨s.rip+63,7,none,none⟩,⟨s.rip+70,2,none,none⟩,⟨s.rip+72,8,none,none⟩]

theorem disable_trace (d : Decision s exports c u) (mode : waitPlan s c = .timer due)
    (run : Segment s.rip (continuation s) u xs v) (size : xs.length = 3) : xs = disableTrace s := by
  have pc : u.rip = s.rip + 63 := by rw [d.next,mode];rfl
  obtain ⟨_,rfl,k,body⟩ := run.uncons 17 pc (n := 2) size
  have first : instruction 17 = ⟨.imulr .q .r15 (.reg .rdx) (some 1000000),7⟩ := by decide +kernel
  have second : instruction 18 = ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ := by decide +kernel
  have third : instruction 19 = ⟨.lea .q .rsi (atStack 168),8⟩ := by decide +kernel
  rw [first] at body
  change Segment s.rip (continuation s) (scaleTick u) _ v at body
  have f := scale_tick d.live (reachable_deadline d mode)
  have g := clear_reg f.active .rdi 2
  have pos : (scaleTick u).rip = s.rip + 70 := by rw [f.next,pc,BitVec.add_assoc]; rfl
  have next : (step (instruction 18) (scaleTick u)).rip = s.rip+72 := by
    rw [second]
    change (clearReg (scaleTick u) .rdi 2).rip = _
    rw [g.next,pos,BitVec.add_assoc]
    rfl
  rw [body.two 18 19 pos next k, first,third]
  change Access.mk u.rip 7 none none :: observe (scaleTick u) (instruction 18) ::
    [⟨(step (instruction 18) (scaleTick u)).rip,8,none,none⟩] = _
  rw [next,second]
  change [Access.mk u.rip 7 none none,⟨(scaleTick u).rip,2,none,none⟩,⟨s.rip+72,8,none,none⟩] = _
  rw [pos,pc]
  rfl

def toDisable (s : Cpu) := guardTrace s ++ disableTrace s ++
  [Access.mk (s.rip+80) 5 none (some (sp s-8,8))]

def timerTrace (s : Cpu) := guardTrace s ++ (disableTrace s ++ callTrace s Site.disable)

theorem Execution.timer (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (mode : waitPlan s c = .timer due)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip) :
    ∃ w rest, tr.body = timerTrace s ++ rest ∧ At s exports w 80 ∧ w.regs.r15.toNat = due ∧
      let u := serviceState Site.disable.image exports w
      u.rip = exports Service.cancellationState.symbol ∧
      request .cancellationState u = .cancelState 0 (sp s+168) ∧
      u.mem.readSize .q u.regs.rsp = s.rip + 85 ∧
      Starts s api c tr (toDisable s) (beforeService Site.disable.image w) ∧
      Starts s api c tr (timerTrace s) u ∧
      Replay s.rip (continuation s) exports u rest actions t := by
  obtain ⟨v,tail,eq,d,⟨_,now,lead⟩,run⟩ := h.guard e.start layout last
  obtain ⟨xs,w,pre,size,ready,_,tick,args⟩ := disable_setup e.layout d mode
  have call := enter ready e.layout Site.disable _ args
  have prefixRun := pre.block.append (call.steps.1.block.append (call.steps.2.1.block Site.disable.member))
  have trace := call.trace_exact e.layout
  unfold path at trace
  rw [disable_trace d mode pre size,trace] at prefixRun
  obtain ⟨rest,cut,back⟩ := Series.localPrefix (replay_rules layout) run last.outside prefixRun
  refine ⟨w,rest,?_,ready,tick,call.symbol,call.arguments,call.value,⟨_,now,?_⟩,⟨_,now,lead.append prefixRun⟩,back⟩
  · simp only [eq,cut,timerTrace,List.append_assoc]
  · have raw := (lead.append pre.block).append call.steps.1.block
    rw [disable_trace d mode pre size,invocation_access,if_neg Site.disable.normal,ready.stack,ready.site] at raw
    exact raw

end Timer

end Discv5.ShellReceive.MacOS.X86_64
