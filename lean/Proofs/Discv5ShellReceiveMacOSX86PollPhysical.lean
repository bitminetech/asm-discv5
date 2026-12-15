import Proofs.Discv5ShellReceiveMacOSX86PollStage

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

theorem guard_bound (s : Cpu) : (guardTrace s).length ≤ 6 := by
  unfold guardTrace
  split <;> simp [deadlineTrace,horizonTrace,compareTrace]

theorem Execution.poll_physical (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : PollABI)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) (out : PairOutput poll)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    let k := l.polled s exports
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧ Held s p old q 0 v.mem ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      PairRoute s exports p v poll ∧ v.regs.r13 = 0 ∧ LoadedAt s v exports k ∧
      (guardTrace s ++ ys).length ≤ 101 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) (pollChecks s p old q abi r result out) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        (changeBytes k.writes v) := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨v,held,armed,kept,time,valid,route,err,path,_⟩ :=
    poll_stage e targets d mode old abi opened loc fresh owner result ok out loaded area handler socket
  obtain ⟨ys,events,bound,trace,run⟩ := path.attach entry
  exact ⟨u,v,ys,events,d,entry,held,armed,kept,time,valid,route,err,path.loaded,
    by rw [List.length_append]; have := guard_bound s;omega,trace,run⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
