import Proofs.Discv5ShellReceiveMacOSX86AllocateGuard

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


variable {process : ProcessView} {q : Queue} {old : CancelState} {x : Val} {size : Nat}

theorem select_enter_stage (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (guard : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, SelectEnter s u exports process old guard tr v ∧ tr.length = 11 ∧
      At s exports v 476 ∧ Held s process old q 0 v.mem ∧ v.mem = pushed s 433 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec ∧
      stackRequest .allocateSet v = allocRequest x q.fd.toBitVec ∧
      Stage watch s exports u v l (l.advance s exports Site.disableAllocate.image) 16
        [allocateMaskCheck s process old guard] := by
  obtain ⟨front,w,call,k,point,keep,mem,e,f,lead⟩ := allocate_mask_stage a h held guard current area
  have word : w.mem.readSize .d (sp s+152) = x := by
    rw [mem]; exact ((Field.refl s 152 4 _).push 433 (by decide)).dword.trans fd
  obtain ⟨tail,v,j,run,post,same,err,ready,tick,args⟩ := allocate_args a point word keep.fd b
  have last := Stage.fromBlock (allocate_block point) a.outside area lead.loaded run j
    (by rw [same];exact Preserves.refl _ _ _) (fun _ => allocate_data point.live) point.stack
  exact ⟨_,v,⟨front,w,tail,rfl,call,run⟩,by simp [k,j],post,by rw [same];exact keep,
    same.trans mem,err.trans e,ready.trans f,tick,args,lead.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
