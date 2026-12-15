import Proofs.Discv5ShellReceiveMacOSX86SocketReleaseStage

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

theorem Execution.socket_physical {x y : BitVec 16} {ready : x ≠ 0}
    (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI) (back : CleanupTargets s)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) x y ready))
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    let k := (l.polled s exports).released s exports
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      Disarmed old table q due ∧ Owns table req.socket ∧
      At s exports v 741 ∧ v.regs.r13 = 0 ∧ LoadedAt s v exports k ∧
      (guardTrace s ++ ys).length ≤ 137 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) (pollChecks s p old q abi.poll r result out ++
            releaseChecks s p old q abi.release) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        (changeBytes k.writes v) := by
  obtain ⟨u,v,ys,events,d,guardRun,held,armed,kept,time,valid,route,err,loaded,len,cert,path⟩ :=
    h.poll_physical e targets layout last mode old abi.poll opened loc fresh owner result ok out
      init area handler socket
  obtain ⟨site,word⟩ := route
  have test : pairSocketReady v = true := by
    rw [pairSocketReady,word,widened_zero,decide_eq_false ready];rfl
  obtain ⟨_,z,_,_,point,clear,stage⟩ :=
    release_socket_stage e back site held abi.release test err loaded area handler
  obtain ⟨tail,more,n,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  exact ⟨u,z,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,⟨.exitPoll ..,released old fresh⟩,
    owner,point,clear,stage.loaded,by rw [← List.append_assoc,List.length_append];omega,
    cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
