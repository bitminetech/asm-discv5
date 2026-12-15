import Proofs.Discv5ShellReceiveMacOSArm64SelectRunStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

open Discv5.ShellReceive (DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {due : Nat} {req : ReceiveRequest} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration samples.origin due}
    {poll : PairPollResult due samples.origin} {u : State} {start : StartTrace}


variable {trace : Trace} {actions : List Action}

open Discv5.ShellReceive.MacOSQueue (Ownership)

theorem Execution.select_physical {bitmap : Address}
    (h : Execution s exports api samples trace actions t)
    (e : SelectLoans s api exports p req table q bitmap)
    (layout : ExportLayout s.pc exports) (last : ExternalPC s.pc t.pc)
    (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due) (f : Fallback samples due q)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : SocketBytes watch s) (heap : BitmapArea watch (context s exports p) bitmap (readFD req) (timerFD q))
    {result : SelectCompletion due samples.origin} (outcome : SelectOutput result) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest j checks z ys more,
      BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid samples.origin ∧
      (∃ tr, ThroughSelect s api exports p req bitmap f result outcome tr z) ∧
      SavedFrame (Now.childState s) z ∧ Active c z ∧ HeapSpace c z.mem f.old q bitmap ∧
      SelectRoute c z result ∧ z.readReg64 (.gpr 23) = 0 ∧
      LoadedAt c z ((j.polled c).selected c) ∧ (xs ++ ys).length ≤ 263 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more (changeBytes ((j.polled c).selected c).writes z)
        ((checks ++ pollChecks c f.old f.abi f.opened f.reg f.result f.wait f.output) ++
          selectChecks c f.old f.choice bitmap (readFD req) (timerFD q) outcome) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) (changeBytes ((j.polled c).selected c).writes z) := by
  obtain ⟨w,dest,j,checks,v,ys,more,pre,guard,⟨start,run⟩,saved,active,grant,memory,route,clear,
    resource,retained,time,valid,loaded,len,pc,args,beginning,scaled,cert,path⟩ :=
    h.poll_physical e.entry layout last init mode e.layout e.frame e.buffers e.apart e.fresh e.owner
      f.old f.abi f.valid f.result f.receipt f.wait f.output area handler socket
  let ctx := context s exports p
  obtain ⟨size,live⟩ := e.capacity
  have bounds := pair_bounds e.fresh e.owner live
  have read := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) e.frame)
  have write := (memory.effect.writable _ _).trans e.entry.wait.frame
  have access := e.allocation.keep memory.effect
  obtain ⟨tail,z,body,_,post,branch,stage⟩ :=
    select_run_stage e.entry.area ⟨active,route.1,write⟩ access (run.socket_fd e.buffers)
      grant.fd read grant route.2 bounds f.choice result outcome loaded area heap
  have space := post.heap e.entry.area access grant (e.scratch.keep memory.effect) write
  obtain ⟨mid,es,m,steps⟩ := stage.path
  have binder : (j.polled ctx).binder = l.binder := guard.binder
  rw [binder] at steps
  have total := path.append steps.run
  rw [List.append_assoc,List.append_assoc] at total
  exact ⟨w,dest,j,checks,z,ys ++ mid,more ++ es,pre,guard,resource,retained,time,valid,
    ⟨⟨start.start,start.timed ++ tail⟩,start.timed,tail,v,rfl,run,body,memory,post⟩,
    saved_trans saved post.saved,post.live,space,branch,post.err.trans clear,stage.loaded,
    by rw [← List.append_assoc,List.length_append];omega,pc,args,beginning,scaled,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
