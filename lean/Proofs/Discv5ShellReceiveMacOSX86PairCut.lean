import Proofs.Discv5ShellReceiveMacOSX86RegistrationCut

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

def AtPairPoll (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (l : Loader)
    (tr : Trace) (p : ProcessView) (req : ReceiveRequest) (table : DescriptorTable) (q : Queue)
    (old : CancelState) (r : QueueOutput) (due : Nat) (abi : PollABI)
    (reg : Registration c.value.toNat due) (result : RegisterOutput reg) : Prop :=
  let k := (l.setup s exports).advance s exports Site.arm.image
  ∃ u w v ys events tail dest, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
    w.regs.r15.toNat = due ∧ v.mem = registerMemory s p (pushed s 304 (registerInput s w)) reg ∧
    Armed old table q due ∧ Owns (reserve table q) req.socket ∧
    reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
    (old = .enabled → Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (guardTrace s ++ ys ++ tail).length ≤ 94 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
        (changeBytes k.writes v) (setupChecks s p old abi.timer.setup r ++
          [registerCheck s p q result abi.timer.register]) ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
      (changeBytes k.writes v) ∧
    dest.rip = exports Service.poll.symbol ∧ request .poll dest = pairArgs s ∧
    PairInput s q dest.mem ∧ CleanupReady s exports p dest.mem old q 0 ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys ++ tail)
      (events ++ k.events s Site.pair.image) dest ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ k.events s Site.pair.image, SafeBoundary watch s.rip e)

theorem Execution.pair_physical (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : PollABI)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) (back : CleanupTargets s)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    AtPairPoll watch s exports api c l tr p req table q old r due abi reg result := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨_,_,_,w,_,_,_,ready,tick,held,first⟩ :=
    setup_stage e.layout d mode e.failed old abi.timer.setup opened loc loaded area handler
  obtain ⟨_,_,_,v,_,_,_,kept,zero,dest,mem,second⟩ :=
    registration_stage e.layout targets ready held result abi.timer.register first.loaded area
  obtain ⟨site,clean⟩ := installed_timer dest ok
  obtain ⟨ys,events,bound,cert,path⟩ := (first.append second).attach entry
  obtain ⟨tail,z,n,pc,arg,data,eq,run,tailSafe,bindSafe⟩ :=
    pair_arrival e.layout site kept second.loaded area socket abi.wait
  have keep := (pair_frame e.layout kept).2.1.keep ((QueueFrame.refl _ _ _).push e.layout 383)
  have final := keep.edited area handler (second.loaded.support_after Site.pair) eq
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued ok
  exact ⟨u,w,v,ys,events,tail,z,d,entry,tick,mem,⟨owns_queue old fresh,.arm ..⟩,
    MacOSQueue.reserve_preserves_socket table q req.socket fresh owner,time,valid,
    fun enabled => Lifetime.cancel_armed due enabled fresh,
    by simp only [List.length_append];have := guard_bound s;omega,
    cert,path,pc,arg,data,final.ready e.layout back loc,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
