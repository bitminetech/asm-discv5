import Proofs.Discv5ShellReceiveMacOSX86Silent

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

def disableCheck (s : Cpu) (p : ProcessView) (old : CancelState) (abi : NativeVolatile) : Contract :=
  expects .cancellationState (.cancelState 0 (sp s+168)) (sp s-8) (s.rip+85) abi
    (fun dest reply => Binding.SameReply reply (setCancelReturn p dest.mem (sp s+168) (cancelWord old)))

theorem disable_stage {c : ClockReply} {due : Nat} (a : Layout s process)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due) (old : CancelState)
    (abi : NativeVolatile) (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, DisableRun s u exports process old abi tr v ∧ tr.length = 5 ∧ At s exports v 85 ∧
      v.regs.r15.toNat = due ∧
      v.mem = (pushed s 80 u.mem).writeSize .d (sp s+168) ((cancelWord old).toBitVec.zeroExtend 64) ∧
      Stage watch s exports u v l (l.advance s exports Site.disable.image) 10 [disableCheck s process old abi] := by
  obtain ⟨start,w,run,n,h,mem,tick,args⟩ := disable_setup a d mode
  have delta : Preserves s process w.mem (disableReturn s w process old).memory := by
    rw [disable_memory a]
    exact (pushed_frame s _ w.mem process).localWrite 168 .d _ (by decide)
  obtain ⟨tail,v,call,k,post⟩ := invoke h a Site.disable _ args abi _ delta
  have startAt : At s exports u 63 := ⟨d.toContext,by rw [d.next,mode];rfl⟩
  have lead := Stage.silent run current area mem n
    (disable_silent startAt (reachable_deadline d mode) run n)
  have save := Invocation.cancel_visit (old := old) (mode := 0) (ptr := sp s+168)
    call h a lead.loaded area (.inr rfl)
  exact ⟨_,v,⟨start,w,tail,rfl,run,call⟩,by simp [n,k],post.active,
    by rw [post.tick,tick],by rw [post.memory,disable_memory a,mem],lead.append save.stage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
