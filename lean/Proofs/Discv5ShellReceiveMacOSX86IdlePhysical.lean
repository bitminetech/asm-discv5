import Proofs.Discv5ShellReceiveMacOSX86IdleResultStage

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

open Discv5.ShellReceive (Event)
open Discv5.ShellReceive.X86_64.Linux (EventImage)

theorem Execution.idle_physical {event : Event} (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI) (back : CleanupTargets s)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) (out : PairOutput poll)
    (finish : IdleResult poll event) (idle : IdleArea watch s)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      Disarmed old table q due ∧ Owns table req.socket ∧
      Completion req (waitPlan s c) c.value.toNat event ∧ Restored s v ∧ EventImage s v event ∧
      (guardTrace s ++ ys).length ≤ 158 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v (pollChecks s p old q abi.poll r result out ++
            idlePairChecks s p old q poll abi.lookup abi.release) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,v,ys,events,d,guardRun,held,armed,kept,time,valid,route,err,loaded,len,cert,path⟩ :=
    h.poll_physical e targets layout last mode old abi.poll opened loc fresh owner result ok out
      init area handler socket
  obtain ⟨_,z,_,_,restored,img,stage⟩ :=
    pair_idle_stage e back held err finish route abi.lookup abi.release loaded area handler idle
  obtain ⟨tail,more,n,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  refine ⟨u,_,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,
    ⟨.exitPoll ..,released old fresh⟩,owner,?_,returned_edits restored _,
    idle_edits finish img stage.loaded idle,?_,cert.join steps,total⟩
  · cases finish with
    | error code good => exact .pollError code good
    | elapsed tick ordered activated => exact .timerElapsed due tick mode ordered activated
  · rw [← List.append_assoc,List.length_append];omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
