import Proofs.Discv5ShellReceiveMacOSX86SelectRunStage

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

theorem Execution.select_physical {bitmap : Val}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (space : SetSpace s p bitmap (socketWord s) q.fd.toBitVec)
    (heap : BitmapArea watch s p bitmap (socketWord s) q.fd.toBitVec) (abi : SelectABI)
    {result : SelectCompletion due c.value.toNat} (outcome : SelectOutput result) :
    let k := (l.polled s exports).selected s exports
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      Held s p f.old q bitmap v.mem ∧ v.regs.r13 = 0 ∧ SelectRoute s exports p v result ∧
      LoadedAt s v exports k ∧ (guardTrace s ++ ys).length ≤ 159 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) (pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
            selectChecks s p f.old q f.choice abi bitmap (socketWord s) outcome) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        (changeBytes k.writes v) := by
  obtain ⟨u,v,ys,events,size,d,guardRun,held,armed,kept,time,valid,point,err,zero,fd,b,loaded,len,cert,path⟩ :=
    h.retry_physical e layout last mode f init area handler socket
  obtain ⟨_,z,_,_,post,code,route,stage⟩ :=
    select_run_stage e.entry.layout e.set e.targets point held fd b space zero f.choice abi outcome
      loaded area handler heap
  obtain ⟨mid,es,m,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  exact ⟨u,z,ys ++ mid,events ++ es,d,guardRun,armed,kept,time,valid,post,code.trans err,route,stage.loaded,
    by rw [← List.append_assoc,List.length_append];omega,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
