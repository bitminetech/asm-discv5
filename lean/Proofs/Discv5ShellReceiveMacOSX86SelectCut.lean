import Proofs.Discv5ShellReceiveMacOSX86SelectVisit
import Proofs.Discv5ShellReceiveMacOSX86ThroughSelect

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

def AtSelectCall (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (l : Loader)
    (tr : Trace) (p : ProcessView) (req : ReceiveRequest) (table : DescriptorTable) (q : Queue)
    (due : Nat) (f : Fallback c due q) (bitmap : Val) (abi : SelectABI) : Prop :=
  let k := (l.polled s exports).prepared s exports
  ∃ u v ys events tail dest, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
    Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
    f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
    (f.old = .enabled → Ownership f.old ⟨.armed q due,reserve table q,f.old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (guardTrace s ++ ys ++ tail).length ≤ 152 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
        (changeBytes k.writes v) (pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
          prepareChecks s p f.old f.choice abi.enable bitmap (socketWord s) q.fd.toBitVec) ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
      (changeBytes k.writes v) ∧
    dest.rip = exports Service.select.symbol ∧ request .select dest = waitSet bitmap (socketWord s) q.fd.toBitVec ∧
    ReadySet s p f.old q bitmap (socketWord s) dest.mem ∧
    (∃ size, PairBounds (socketWord s) q.fd.toBitVec size) ∧ CleanupReady s exports p dest.mem f.old q bitmap ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys ++ tail)
      (events ++ k.events s Site.selectWait.image) dest ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ k.events s Site.selectWait.image, SafeBoundary watch s.rip e)

theorem Execution.select_wait_physical {bitmap : Val}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (space : SetSpace s p bitmap (socketWord s) q.fd.toBitVec)
    (heap : BitmapArea watch s p bitmap (socketWord s) q.fd.toBitVec) (abi : SelectABI) :
    AtSelectCall watch s exports api c l tr p req table q due f bitmap abi := by
  obtain ⟨u,v,ys,events,size,d,guardRun,held,armed,kept,time,valid,point,err,zero,fd,b,loaded,len,cert,path⟩ :=
    h.retry_physical e layout last mode f init area handler socket
  obtain ⟨_,z,_,_,atCall,ready,_,_,args,stage⟩ :=
    to_select_stage e.entry.layout e.set point held fd b space f.choice abi.enable loaded area heap
  obtain ⟨mid,es,m,steps⟩ := stage.path
  have total := path.append steps.run
  rw [List.append_assoc] at total
  obtain ⟨tail,dest,n,pc,arg,data,run,tailSafe,bindSafe⟩ :=
    select_arrival atCall e.entry.layout args ready space stage.loaded area handler heap abi.wait
  exact ⟨u,z,ys ++ mid,events ++ es,tail,dest,d,guardRun,armed,kept,time,valid,
    fun enabled => Lifetime.cancel_armed due enabled e.fresh,
    by rw [← List.append_assoc,List.length_append,List.length_append];omega,
    cert.join steps,total,pc,arg,data,⟨size,b⟩,data.queue.ready e.entry.layout e.set.toCleanupTargets e.loc,
    total.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
