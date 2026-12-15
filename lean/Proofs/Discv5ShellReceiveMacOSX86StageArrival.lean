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


theorem Stage.arrive {limit : Nat}
    (setup : Stage watch s exports u v l l limit []) (area : LoadArea watch s p)
    (h : At s exports v pc) (a : Layout s p) (site : Site pc op)
    (args : stackRequest op v = arg) (abi : NativeVolatile) :
    ∃ xs dest, xs.length ≤ limit + 7 ∧ dest.rip = exports op.symbol ∧
      request op dest = arg ∧
      Binding.SameBytes (Binding.overlay (l.advance s exports site.image).writes (pushed s pc v.mem)) dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s site.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s site.image, SafeBoundary watch s.rip e) := by
  let reply : Return := ⟨0,u.mem⟩
  have call : Invocation s exports site v arg abi reply (Timer.path site v)
      (resume (serviceState site.image exports v) abi reply) := ⟨enter h a site _ args,rfl⟩
  obtain ⟨front,enter,req,mem,_⟩ := call.physical h a (setup.loaded.site_loaded area site)
  obtain ⟨lead,events,n,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,enter,req,mem,cert.run.append front,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · intro o ho
    rcases List.mem_append.mp ho with lead | stub
    · exact cert.readsWrites o lead
    exact call.safe_path h area.guardCode area.routes o stub
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ site.member)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
