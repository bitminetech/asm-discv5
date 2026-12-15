import Proofs.Discv5ShellReceiveMacOSX86TailClose

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}


structure CleanupTargets (s : Cpu) : Prop where
  enter : canonical (s.rip+916) = true
  close : canonical (s.rip+937) = true

def cleanupChild (s u : Cpu) := (u.push .q (s.rip+640)).setRip (s.rip+916)

theorem cleanup_child (a : Layout s process) (t : CleanupTargets s)
    (h : At s exports u 635) (d : Detached s process old q bitmap u.mem)
    (arg : u.regs.rdi = sp s+160) :
    let x := cleanupChild s u
    ∃ tr, tr.length = 1 ∧ Segment s.rip (continuation s) u tr x ∧
      Cleanup.Point s.rip exports x 916 ∧
      x.mem.readSize .q (x.regs.rdi+48) = bitmap ∧
      x.mem.readSize .d x.regs.rdi = q.fd.toBitVec ∧
      x.mem.readSize .q x.regs.rsp = s.rip+640 ∧ x.mem = pushed s 635 u.mem := by
  have call := h.retire a.outside 122 (by decide +kernel) ⟨.call (.rel 276),5⟩ (by decide +kernel)
  have target : u.rip+5#64+276 = s.rip+916 := by rw [h.site,BitVec.add_assoc,BitVec.add_assoc];rfl
  have link : u.rip+5#64 = s.rip+640 := by rw [h.site,BitVec.add_assoc];rfl
  rw [Discv5.Bucket.X86_64.call_effect u 276 h.live (by rw [target];exact t.enter),target,link] at call
  let x := cleanupChild s u
  have mem : x.mem = pushed s 635 u.mem := by
    change u.mem.writeSize .q (u.regs.rsp-8) (s.rip+640) = _
    rw [h.stack];rfl
  have delta : Preserves s process u.mem x.mem := by rw [mem]; exact pushed_frame _ _ _ _
  have stable := h.stable.preserved a.protectedArea delta
  have after : Detached s process old q bitmap x.mem := by
    rw [mem]; exact d.keep ((QueueFrame.refl _ _ _).push a 635)
  have pointer : x.regs.rdi+48 = sp s+208 := by
    change u.regs.rdi+48 = _
    rw [arg,BitVec.add_assoc];rfl
  refine ⟨_,rfl,call,⟨h.live,stable.image,stable.imports,rfl⟩,?_,?_,?_,mem⟩
  · change x.mem.readSize .q (x.regs.rdi+48) = _
    rw [pointer];exact after.pointer
  · change x.mem.readSize .d u.regs.rdi = _
    rw [arg]; exact after.fd
  · exact Discv5.Bucket.X86_64.read_write_word _ _ _

def DirectCall (s u : Cpu) (exports : String → Val) (p : ProcessView) (q : Queue)
    (abi : NativeVolatile) (r : Cleanup.CloseResult) (tr : List Access) (v : Cpu) :=
  ∃ pre tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre (cleanupChild s u) ∧
    Cleanup.DirectRun s.rip (continuation s) exports p (cleanupChild s u) q.fd.toUInt32 abi r tail v

theorem direct_call (a : Layout s process) (t : CleanupTargets s)
    (h : At s exports u 635) (d : Detached s process old q 0 u.mem)
    (arg : u.regs.rdi = sp s+160) (abi : NativeVolatile) (r : Cleanup.CloseResult) :
    ∃ tr v, DirectCall s u exports process q abi r tr v ∧ tr.length = 7 ∧
      At s exports v 640 ∧ Detached s process old q 0 v.mem ∧
      v.mem = setErrno process (pushed s 635 u.mem) r.errno ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨pre,k,run,point,ptr,fd,ret,mem⟩ := cleanup_child a t h d arg
  obtain ⟨tail,v,body,n,post,write⟩ := Cleanup.direct point ⟨a.outside,t.close,a.target⟩ ptr fd process abi r
  have same : v.mem = setErrno process (pushed s 635 u.mem) r.errno := by rw [write,mem]
  have delta : Delta s process u.mem v.mem := by
    rw [same];exact ((Delta.refl _ _ _).push a 635).errno a r.errno
  have stack : v.regs.rsp = u.regs.rsp := by
    rw [post.stack]
    exact BitVec.sub_add_cancel _ _
  have ctx := preserved_context a h.toContext delta.outside post.live post.df stack post.bx post.event
  exact ⟨_,v,⟨pre,tail,rfl,run,body⟩,by simp [k,n],⟨ctx,post.pc.trans ret⟩,d.keep delta.queue,
    same,post.error,post.ready⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
