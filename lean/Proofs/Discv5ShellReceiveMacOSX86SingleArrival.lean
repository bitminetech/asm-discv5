import Proofs.Discv5ShellReceiveMacOSX86SinglePhysical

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

theorem single_arrival (d : Decision s exports c u) (loans : PollLoans s)
    (select : NoTimer (waitPlan s c)) (a : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (abi : NativeVolatile) :
    ∃ xs dest, xs.length ≤ 14 ∧ dest.rip = exports Service.poll.symbol ∧
      request .poll dest = singleRequest s (waitPlan s c) ∧ SingleRecord s (sp s) dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s pollImport) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s pollImport, SafeBoundary watch s.rip e) := by
  obtain ⟨v,_,h,args,data,setup⟩ := single_setup_stage d loans select a current area socket
  let w := singlePollCall v
  let reply : Return := ⟨0,u.mem⟩
  have call : Invocation s exports singleSite w (singleRequest s (waitPlan s c)) abi reply
      (path singleSite w) (afterPoll exports v abi reply) := ⟨enter h a singleSite _ args,rfl⟩
  obtain ⟨front,pc,arg,mem,_⟩ := call.physical h a (setup.loaded.site_loaded area singleSite)
  obtain ⟨lead,events,n,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,pc,arg,record_edited area (setup.loaded.support_after singleSite) mem data,
    cert.run.append front,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · intro o ho
    rcases List.mem_append.mp ho with lead | stub
    · exact cert.readsWrites o lead
    exact call.safe_path h area.guardCode area.routes o stub
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ singleSite.member)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
