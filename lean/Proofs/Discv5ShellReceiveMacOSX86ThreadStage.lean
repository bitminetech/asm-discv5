import Proofs.Discv5ShellReceiveMacOSX86AcquireStage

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

def threadCheck (s : Cpu) (p : ProcessView) (abi : NativeVolatile) : Contract :=
  expects .currentThread .self (sp s-8) (s.rip+110) abi
    (fun dest reply => reply.value = p.thread ∧ Binding.SameBytes reply.memory dest.mem)

theorem store_queue_stage {q : Queue} (h : At s exports u 98)
    (store : Segment s.rip (continuation s) u xs v) (len : xs.length = 1)
    (mem : v.mem = fdStore s u.mem q) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u v l l 1 [] := by
  have frame : Preserves s p u.mem v.mem := by
    rw [mem];exact (Preserves.refl s p _).localWrite 160 .d q.fd.toBitVec (by decide)
  rw [← len]
  apply Stage.segment store current (current.frame area frame) area
  obtain ⟨tail,rfl,n,_⟩ := store.uncons 24 h.site (n := 0) len
  have decoded : instruction 24 = ⟨.mov .d (.mem (atStack 160)) (.reg .rax),7⟩ := by decide +kernel
  rw [List.eq_nil_of_length_eq_zero n,decoded]
  intro addr allowed o m
  rw [List.mem_singleton.mp m]
  refine ⟨by simp [ReadOutside,observe],?_⟩
  intro dst count eq
  have pos : some (sp s+160,4) = some (dst,count) := by
    simpa [observe,atStack,Ea.addr,Ea.offset,Regs.get,h.stack,Size.bytes] using eq
  cases pos
  intro j hj
  have same := (area.data _ allowed).2.1 (160+j) (by omega)
  rwa [BitVec.ofNat_add,← BitVec.add_assoc] at same

theorem thread_stage {q : Queue} (h : At s exports u 98) (a : Layout s p)
    (fd : Value.trunc .d u.regs.rax = q.fd.toBitVec) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    ∃ tr v, ThreadRun s u exports p abi tr v ∧ tr.length = 3 ∧ At s exports v 110 ∧
      v.mem = pushed s 105 (fdStore s u.mem q) ∧ v.regs.rax = p.thread ∧
      v.regs.r15 = u.regs.r15 ∧
      Stage watch s exports u v l (l.advance s exports Site.thread.image) 8 [threadCheck s p abi] := by
  obtain ⟨pre,w,k,store,point,mem,tick⟩ := store_queue h a fd
  obtain ⟨tail,v,call,n,post⟩ := invoke point a Site.thread .self rfl abi (threadReply s w p)
    (pushed_frame s 105 w.mem p)
  have lead := store_queue_stage h store k mem current area
  exact ⟨_,v,⟨pre,w,tail,rfl,store,call⟩,by simp [k,n],post.active,
    post.memory.trans (congrArg (pushed s 105) mem),post.value,post.tick.trans tick,
    lead.append (call.thread_visit point a lead.loaded area).stage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
