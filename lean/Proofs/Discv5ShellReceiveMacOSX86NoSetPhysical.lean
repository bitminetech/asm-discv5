import Proofs.Discv5ShellReceiveMacOSX86RetryPhysical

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

open Discv5.ShellReceive (validError)
open Discv5.ShellReceive.X86_64.Linux (EventImage)

theorem Execution.no_set_physical (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (err : UInt32) (positive : validError .macos err) (owners : Val → Option Nat) (idle : IdleArea watch s) :
    let event := nativeIdle err
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧
      Lifetime.Restores (Lifetime.installed table owners f.old q) table owners f.old q req.socket ∧
      Completion req (waitPlan s c) c.value.toNat event ∧ event ≠ .idle 0 ∧
      Restored s v ∧ EventImage s v event ∧ (guardTrace s ++ ys).length ≤ 175 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v (pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
            noSetChecks s p f.old q f.choice (socketWord s) err f.abi.lookup f.abi.release) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events v := by
  obtain ⟨u,v,ys,events,_,d,guardRun,held,armed,kept,time,valid,point,_,zero,fd,b,loaded,len,cert,path⟩ :=
    h.retry_physical e layout last mode f init area handler socket
  obtain ⟨_,z,_,_,restored,img,stage⟩ :=
    no_set_stage e.entry e.set point held fd b zero err f.choice f.abi.lookup f.abi.release
      loaded area handler idle
  obtain ⟨tail,more,n,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  exact ⟨u,_,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,
    ⟨.exitPoll ..,released f.old e.fresh⟩,e.owner,Lifetime.no_buffer f.old owners e.fresh e.owner,
    .selectAllocationError due mode err positive,native_idle_nonzero err positive,
    returned_edits restored _,idle_code_edits img stage.loaded idle,
    by rw [← List.append_assoc,List.length_append];omega,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
