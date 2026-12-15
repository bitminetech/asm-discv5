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


theorem enable_arrival {old : CancelState} {q : Queue} {bitmap : Val}
    (a : Layout s p) (h : At s exports u pc) (r : RestoreAt pc)
    (held : Held s p old q bitmap u.mem) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (ha : HandlerArea watch s p) :
    let writes := (l.advance s exports r.site.image).writes
    ∃ xs dest, xs.length ≤ 9 ∧ dest.rip = exports Service.cancellationState.symbol ∧
      request .cancellationState dest = .cancelState (cancelWord old) 0 ∧
      Binding.SameBytes (Binding.overlay writes (pushed s (pc+9) u.mem)) dest.mem ∧
      Held s p old q bitmap dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s r.site.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s r.site.image, SafeBoundary watch s.rip e) := by
  obtain ⟨front,w,k,run,point,mem,_,_,_,args⟩ := restore_setup h a r held.saved
  have lead := restore_lead h r run k mem current area
  obtain ⟨xs,dest,len,enter,arg,eq,steps⟩ := lead.arrive area point a r.site args abi
  rw [mem] at eq
  have last := held.keep ((QueueFrame.refl _ _ _).push a (pc+9))
  exact ⟨xs,dest,len,enter,arg,eq,last.edited area ha (lead.loaded.support_after r.site) eq,steps⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
