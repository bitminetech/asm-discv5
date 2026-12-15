import Proofs.Discv5ShellReceiveMacOSX86HandlerEdits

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


theorem registration_arrival {old : CancelState} {q : Queue}
    (a : Layout s p) (h : At s exports u 199) (held : Held s p old q 0 u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (ha : HandlerArea watch s p)
    (abi : NativeVolatile) :
    let writes := (l.advance s exports Site.arm.image).writes
    ∃ xs dest, xs.length ≤ 22 ∧ dest.rip = exports Service.armQueue.symbol ∧
      request .armQueue dest = armRequest s q ∧
      Binding.SameBytes (Binding.overlay writes (pushed s 304 (registerInput s u))) dest.mem ∧
      Held s p old q 0 dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s Site.arm.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s Site.arm.image, SafeBoundary watch s.rip e) := by
  obtain ⟨pre,x,n,run,point,init,kept⟩ := write_timer a h held
  obtain ⟨args,w,k,prep,site,mem,keep,arg⟩ := arguments a point kept
  have start := Stage.fromBlock (write_block a h) a.outside area current run n
    (by rw [init];exact (timer_frame a _ _).outside) (fun _ => timer_data h.live) h.stack
  have next := Stage.fromBlock (argument_block point) a.outside area start.loaded prep k
    (by rw [mem,noTimeout,← BitVec.add_zero (sp s)]
        exact ((Delta.refl _ _ _).store a 0 .q 0 (by decide)).outside)
    (fun _ => argument_data point.live) point.stack
  obtain ⟨xs,dest,len,pc,args,eq,steps⟩ :=
    (start.append next).arrive area site a Site.arm arg abi
  have last := keep.keep ((QueueFrame.refl _ _ _).push a 304)
  have final := last.edited area ha (next.loaded.support_after Site.arm) eq
  have memory : w.mem = registerInput s u := by rw [mem,init];rfl
  rw [memory] at eq
  exact ⟨xs,dest,len,pc,args,eq,final,steps⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
