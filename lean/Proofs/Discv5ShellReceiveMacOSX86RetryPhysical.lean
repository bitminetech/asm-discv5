import Proofs.Discv5ShellReceiveMacOSX86NoSetStage
import Proofs.Discv5ShellReceiveMacOSX86Retry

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

theorem Execution.retry_physical (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    let k := l.polled s exports
    ∃ u v ys events size, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧ Held s p f.old q 0 v.mem ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      At s exports v 429 ∧ v.regs.r13 = 0 ∧ v.regs.r14 = 0 ∧
      v.mem.readSize .d (sp s+152) = socketWord s ∧ PairBounds (socketWord s) q.fd.toBitVec size ∧
      LoadedAt s v exports k ∧ (guardTrace s ++ ys).length ≤ 101 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) (pollChecks s p f.old q f.abi.poll f.opened f.result f.output) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        (changeBytes k.writes v) := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e.entry layout last init
  obtain ⟨v,held,armed,kept,time,valid,route,err,path,_,_,_,_,_,_,_,body⟩ :=
    poll_stage e.entry e.targets d mode f.old f.abi.poll f.valid e.loc e.fresh e.owner f.result
      f.receipt f.output loaded area handler socket
  obtain ⟨ys,events,bound,trace,run⟩ := path.attach entry
  obtain ⟨_,_,_,_,_,_,setup,_,_,written⟩ := body
  obtain ⟨size,live⟩ := e.capacity
  refine ⟨u,v,ys,events,size,d,entry,held,armed,kept,time,valid,route.1,err,route.2,?_,
    pair_bounds e.entry.start.layout e.fresh e.owner live,path.loaded,
    by rw [List.length_append];have := guard_bound s;omega,trace,run⟩
  rw [written]
  exact retry_descriptor setup.2 f.flags

end Timer

end Discv5.ShellReceive.MacOS.X86_64
