import Proofs.Discv5ShellReceiveMacOSX86SingleArrival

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event ReceiveRequest received)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
variable {req : ReceiveRequest}

open Discv5.Zero.X86_64 (Grants)
variable {rights : Clock.Rights} {tr : Trace} {poll : SocketPoll (waitPlan s c)}
    {out : PollOutput}

def AtSinglePoll (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (l : Loader)
    (tr : Trace) : Prop :=
  ∃ u tail native, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧ (guardTrace s ++ tail).length ≤ 20 ∧
    native.rip = exports Service.poll.symbol ∧
    request .poll native = singleRequest s (waitPlan s c) ∧ SingleRecord s (sp s) native.mem ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ tail)
      (l.events s pollImport) native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ l.events s pollImport, SafeBoundary watch s.rip e)

theorem Execution.single_poll_physical
    (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (init : InitialLoader s exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (select : NoTimer (waitPlan s c)) (wait : NativeVolatile) :
    AtSinglePoll watch s exports api c l tr := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨tail,native,n,enter,arg,data,run,tailSafe,bindSafe⟩ :=
    single_arrival d e.start.setup.call select e.layout loaded area socket wait
  exact ⟨u,tail,native,d,entry,by rw [List.length_append];have := guard_bound s;omega,
    enter,arg,data,entry.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
