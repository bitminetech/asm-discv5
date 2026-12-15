import Proofs.Discv5ShellReceiveMacOSX86ParcelStage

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


open Cleanup (closeImage CloseResult)
variable {q : Queue} {old : CancelState} {process : ProcessView}

theorem direct_stage (h : Cleanup.Point s.rip exports u 916) (a : Cleanup.Code s.rip (continuation s))
    (ptr : u.mem.readSize .q (u.regs.rdi+48) = 0)
    (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec)
    (p : ProcessView) (abi : NativeVolatile) (r : CloseResult)
    (arg : ParcelReads watch s u) (stack : u.regs.rsp = sp s-8)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    ∃ tr v, Cleanup.DirectRun s.rip (continuation s) exports p u q.fd.toUInt32 abi r tr v ∧ tr.length = 6 ∧
      Cleanup.Back u v ∧ v.mem = setErrno p u.mem r.errno ∧
      Stage watch s exports u v l (l.advance s exports closeImage) 11
        [closeCheck s p q.fd.toUInt32 (continuation u) abi r] := by
  obtain ⟨pre,w,k,body,point,saved,rsp,mem,_,desc,first⟩ := dispatch_stage h a ptr fd arg current area
  rw [if_pos rfl] at point
  obtain ⟨tail,v,call,n,post,write⟩ := Cleanup.tail_close a point desc p abi r
  have last := close_tail_stage point a (rsp.trans stack) call first.loaded area
  have link : continuation w = continuation u := by rw [continuation,continuation,mem,rsp]
  rw [link] at last
  exact ⟨_,v,⟨pre,w,tail,rfl,body,call⟩,by simp [k,n],
    ⟨saved.trans post.toSaved,post.live,by rw [post.pc,mem,rsp],by rw [post.stack,rsp]⟩,
    by rw [write,mem],first.append last⟩

theorem direct_call_stage (a : Layout s process) (t : CleanupTargets s)
    (h : At s exports u 635) (d : Detached s process old q 0 u.mem)
    (arg : u.regs.rdi = sp s+160) (abi : NativeVolatile) (r : Cleanup.CloseResult)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, DirectCall s u exports process q abi r tr v ∧ tr.length = 7 ∧
      At s exports v 640 ∧ Detached s process old q 0 v.mem ∧
      v.mem = setErrno process (pushed s 635 u.mem) r.errno ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.advance s exports closeImage) 12
        [closeCheck s process q.fd.toUInt32 (s.rip+640) abi r] := by
  obtain ⟨pre,k,run,point,ptr,fd,ret,mem⟩ := cleanup_child a t h d arg
  have lead : Stage watch s exports u (cleanupChild s u) l l 1 [] := by
    rw [← k]
    apply Stage.segment run current (current.frame area (by rw [mem];exact pushed_frame _ _ _ _)) area
    obtain ⟨rest,rfl,zero,_⟩ := run.uncons 122 h.site (n := 0) k
    have ins : instruction 122 = ⟨.call (.rel 276),5⟩ := by decide +kernel
    rw [List.eq_nil_of_length_eq_zero zero,ins]
    intro addr m o ho
    obtain rfl := List.mem_singleton.mp ho
    change DataApart addr _
    have away := (area.data _ m).1
    rw [← (show u.regs.rsp = sp s from h.stack)] at away
    exact DataApart.store away
  have childStack : (cleanupChild s u).regs.rsp = sp s-8 := by
    change u.regs.rsp-8 = _
    rw [show u.regs.rsp = sp s from h.stack]
  obtain ⟨tail,v,body,n,post,write,last⟩ :=
    direct_stage point ⟨a.outside,t.close,a.target⟩ ptr fd process abi r (parcel_frame area arg) childStack lead.loaded area
  have link : continuation (cleanupChild s u) = s.rip+640 := ret
  rw [link] at last
  have same : v.mem = setErrno process (pushed s 635 u.mem) r.errno := by rw [write,mem]
  have delta : Delta s process u.mem v.mem := by
    rw [same];exact ((Delta.refl _ _ _).push a 635).errno a r.errno
  have stack : v.regs.rsp = u.regs.rsp := by
    rw [post.stack]
    exact BitVec.sub_add_cancel _ _
  have ctx := preserved_context a h.toContext delta.outside post.live post.df stack post.bx post.event
  exact ⟨_,v,⟨pre,tail,rfl,run,body⟩,by simp [k,n],⟨ctx,post.pc.trans ret⟩,d.keep delta.queue,
    same,post.error,post.ready,lead.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
