import Proofs.Discv5ShellReceiveMacOSX86InsertStage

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

theorem set_run_stage (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, SetRun s u exports process old q p x abi tr v ∧ tr.length = 20 ∧
      At s exports v 514 ∧ ReadySet s process old q p x v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec ∧
      Stage watch s exports u v l (l.allocating s exports) 30
        (setAllocationChecks s process old abi p x q.fd.toBitVec) := by
  obtain ⟨front,w,run,k,point,keep,_,word,ptr,e,f,g,zero,lead⟩ :=
    got_set_stage a t h held fd b space abi current area heap
  obtain ⟨tail,v,n,path,post,ready,err,flags,tick,last⟩ :=
    mark_both_stage a point keep word b space ptr zero lead.loaded area heap
  exact ⟨_,v,⟨front,tail,w,rfl,run,path⟩,by simp [k,n],post,ready,err.trans e,flags.trans f,tick.trans g,
    lead.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
