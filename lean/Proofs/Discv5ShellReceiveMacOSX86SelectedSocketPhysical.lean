import Proofs.Discv5ShellReceiveMacOSX86SelectedIdlePhysical
import Proofs.Discv5ShellReceiveMacOSX86SocketPhysical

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

theorem Execution.selected_socket_physical {owners : Val → Option Nat} {timer : Bool}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (alloc : Allocation s p q owners)
    (heap : BitmapArea watch s p alloc.ptr (socketWord s) q.fd.toBitVec)
    (outcome : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timer))
    (room : NestedArea s) :
    let k := ((l.polled s exports).selected s exports).heapReleased s exports
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧
      alloc.Restored f.old table req ∧ At s exports v 741 ∧ v.regs.r13 = 0 ∧ LoadedAt s v exports k ∧
      (guardTrace s ++ ys).length ≤ 205 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) ((pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
            selectChecks s p f.old q f.choice alloc.abi alloc.ptr (socketWord s) outcome) ++
            heapReleaseChecks s p f.old q alloc.ptr alloc.free f.abi.release) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        (changeBytes k.writes v) := by
  obtain ⟨u,v,ys,events,d,guardRun,armed,kept,time,valid,held,err,route,loaded,len,cert,path⟩ :=
    h.select_physical e layout last mode f init area handler socket alloc.space heap alloc.abi outcome
  have test : pairSocketReady v = true := by rw [pairSocketReady,route.2];rfl
  obtain ⟨_,z,_,_,point,clear,stage⟩ :=
    heap_socket_stage e.entry e.set.toCleanupTargets alloc.scratch alloc.space.nonnull alloc.free
      route.1 held f.abi.release test err loaded area handler room
  obtain ⟨tail,more,n,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  exact ⟨u,z,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,⟨.exitPoll ..,released f.old e.fresh⟩,
    e.owner,alloc.lifetime f.old e,point,clear,stage.loaded,by rw [← List.append_assoc,List.length_append];omega,
    cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
