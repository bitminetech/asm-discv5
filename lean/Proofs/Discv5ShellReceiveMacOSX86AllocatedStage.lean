import Proofs.Discv5ShellReceiveMacOSX86BitmapArea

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


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

theorem got_set_stage (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) (current : LoadedAt s u exports l)
    (area : LoadArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, AllocateRun s u exports process old x q.fd.toBitVec abi
        (setReply s process x q.fd.toBitVec u.mem (some p) 0) tr v ∧ tr.length = 15 ∧
      At s exports v 486 ∧ Held s process old q 0 v.mem ∧ v.mem = zeroSet s p x q.fd.toBitVec u.mem ∧
      v.mem.readSize .d (sp s+152) = x ∧ v.regs.rax = p ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec ∧
      ContainsBytes p x q.fd.toBitVec v.mem (fun _ => 0) ∧
      Stage watch s exports u v l (l.allocating s exports) 25
        (setAllocationChecks s process old abi p x q.fd.toBitVec) := by
  let reply := setReply s process x q.fd.toBitVec u.mem (some p) 0
  have d : OnSet p x q.fd.toBitVec (allocMem s u.mem) reply.memory := OnSet.copy p x q.fd.toBitVec (fun _ => 0) (allocMem s u.mem)
  obtain ⟨tr,v,run,k,site,mem,ptr,err,ready,tick,stage⟩ :=
    allocate_stage a h held fd b t.failure abi reply (space.protect d) current area heap.keep
      (fun addr free => (d addr free.2).trans (pushed_frame s 476 _ process addr free.1))
      (fun dest result => Binding.SameReply result
        (allocateSetReturn process dest.mem (some p) (bitmapBytes x q.fd.toBitVec) 0))
      (fun writes support dest mem =>
        ⟨rfl,overlay_copy mem p (fun _ => 0) _ (fun w m => heap.data _ (.inl (support w m)))⟩)
  rw [if_neg (show reply.value ≠ 0 from space.nonnull)] at site
  have keep := (held.keep (alloc_kept a _)).keep (space.queue d)
  refine ⟨tr,v,run,k,site,by rw [mem];exact keep,mem,?_,ptr,err,ready,tick,?_,stage⟩
  · rw [mem]; exact (space.field d 152 4 (by decide)).dword.trans ((alloc_read _ _).trans fd)
  · rw [mem]; exact fun i hi => copy_byte (allocMem s u.mem) p (fun _ => 0) (bitmapBytes x q.fd.toBitVec) i hi (bitmap_fit space)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
