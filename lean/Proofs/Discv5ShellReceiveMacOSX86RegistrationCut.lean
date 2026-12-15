import Proofs.Discv5ShellReceiveMacOSX86RegistrationArrival
import Proofs.Discv5ShellReceiveMacOSX86Interrupted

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

def AtRegisterCall (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (l : Loader)
    (tr : Trace) (p : ProcessView) (req : ReceiveRequest) (table : DescriptorTable) (q : Queue)
    (old : CancelState) (r : QueueOutput) (due : Nat) (abi : SetupABI) : Prop :=
  let k := l.setup s exports
  ∃ u v ys events tail dest, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
    v.regs.r15.toNat = due ∧ OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧
    (old = .enabled → Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (guardTrace s ++ ys ++ tail).length ≤ 74 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
        (changeBytes k.writes v) (setupChecks s p old abi r) ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
      (changeBytes k.writes v) ∧
    dest.rip = exports Service.armQueue.symbol ∧ request .armQueue dest = armRequest s q ∧
    Binding.SameBytes (Binding.overlay (k.advance s exports Site.arm.image).writes
      (pushed s 304 (registerInput s v))) dest.mem ∧
    CleanupReady s exports p dest.mem old q 0 ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys ++ tail)
      (events ++ k.events s Site.arm.image) dest ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ k.events s Site.arm.image, SafeBoundary watch s.rip e)

theorem Execution.registration_physical (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : CleanupTargets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : SetupABI) (install : NativeVolatile)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) :
    AtRegisterCall watch s exports api c l tr p req table q old r due abi := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨_,_,_,v,_,_,_,ready,tick,held,first⟩ :=
    setup_stage e.layout d mode e.failed old abi opened loc loaded area handler
  obtain ⟨ys,events,bound,cert,path⟩ := first.attach entry
  obtain ⟨tail,dest,n,pc,arg,mem,keep,run,tailSafe,bindSafe⟩ :=
    registration_arrival e.layout ready held first.loaded area handler install
  exact ⟨u,v,ys,events,tail,dest,d,entry,tick,owns_queue old fresh,
    MacOSQueue.reserve_preserves_socket table q req.socket fresh owner,
    fun enabled => Lifetime.cancel_before_arm enabled fresh,
    by simp only [List.length_append];have := guard_bound s;omega,
    cert,path,pc,arg,mem,keep.ready e.layout targets loc,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
