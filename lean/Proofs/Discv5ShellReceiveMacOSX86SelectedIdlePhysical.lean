import Proofs.Discv5ShellReceiveMacOSX86SelectedIdleStage
import Proofs.Discv5ShellReceiveMacOSX86SelectPhysical
import Proofs.Discv5ShellReceiveMacOSX86IdlePhysical
import Proofs.Discv5ShellReceiveMacOSX86HeapSocketStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve)
variable {req : ReceiveRequest} {rights : Clock.Rights} {due : Nat} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration c.value.toNat due}
    {poll : PairPollResult due c.value.toNat}

variable {tr : Trace}

open Discv5.ShellReceive.MacOSQueue (Ownership)


open Discv5.ShellReceive (Event)


open Discv5.ShellReceive.X86_64.Linux (EventImage)

theorem Execution.selected_idle_physical {owners : Val → Option Nat} {event : Event}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (alloc : Allocation s p q owners)
    (heap : BitmapArea watch s p alloc.ptr (socketWord s) q.fd.toBitVec)
    {result : SelectCompletion due c.value.toNat} (outcome : SelectOutput result)
    (finish : SelectIdleResult result event) (idle : IdleArea watch s) (room : NestedArea s) :
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧
      alloc.Restored f.old table req ∧ Completion req (waitPlan s c) c.value.toNat event ∧ Restored s v ∧ EventImage s v event ∧
      (guardTrace s ++ ys).length ≤ 226 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v ((pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
            selectChecks s p f.old q f.choice alloc.abi alloc.ptr (socketWord s) outcome) ++
            selectedIdleChecks s p f.old q result alloc.ptr alloc.free f.abi.lookup f.abi.release) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,v,ys,events,d,guardRun,armed,kept,time,valid,held,err,route,loaded,len,cert,path⟩ :=
    h.select_physical e layout last mode f init area handler socket alloc.space heap alloc.abi outcome
  obtain ⟨_,z,_,_,restored,img,stage⟩ :=
    idle_selected_stage e alloc held err finish route f.abi.lookup f.abi.release loaded area handler room idle
  obtain ⟨tail,more,n,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  refine ⟨u,_,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,
    ⟨.exitPoll ..,released f.old e.fresh⟩,e.owner,alloc.lifetime f.old e,?_,returned_edits restored _,
    ?_,?_,cert.join steps,total⟩
  · cases finish with
    | error code good => exact .selectError due mode code good
    | elapsed tick ordered activated => exact .timerElapsed due tick mode ordered activated
  · cases finish <;> exact idle_code_edits img stage.loaded idle
  · rw [← List.append_assoc,List.length_append];omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
