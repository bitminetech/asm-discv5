import Proofs.Discv5ShellReceiveMacOSX86DirectStage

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


variable {old : CancelState} {q : Queue} {process : ProcessView}

def Loader.detached (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.advance s exports Site.disableRelease.image).advance s exports Cleanup.closeImage

def Loader.released (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.detached s exports).advance s exports afterRelease.site.image

def detachChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (abi : ReleaseABI) :=
  [maskCheck s p old abi.disable, closeCheck s p q.fd.toUInt32 (s.rip+640) abi.close abi.result]

def releaseChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (abi : ReleaseABI) :=
  detachChecks s p old q abi ++ [restoreCheck s p 640 old abi.restore]

theorem before_restore_stage (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 598)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (handler : HandlerArea watch s process) :
    ∃ tr v, BeforeRestore s u exports process old q abi tr v ∧ tr.length = 15 ∧
      At s exports v 640 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.detached s exports) 25 (detachChecks s process old q abi) := by
  obtain ⟨front,x,call,k,point,keep,_,err,ready,first⟩ := mask_stage a h held abi.disable current area
  obtain ⟨body,y,n,run,site,d,_,arg,e,f⟩ := unlink a point keep
  obtain ⟨_,len,path⟩ := (unlink_block a point keep).run a.outside
  rw [cleanup_unlink x point.live] at path
  have eq := (Retired.same_length (step := LinkedStep s.rip (continuation s)) linked_unique
    run.block path.block (n.trans len.symm)).2
  have second := unlink_stage a point keep first.loaded area handler
  rw [← eq] at second
  obtain ⟨tail,v,last,j,post,kept,_,e',f',third⟩ :=
    direct_call_stage a t site d arg abi.close abi.result second.loaded area
  exact ⟨_,v,⟨front,body,tail,x,y,rfl,call,run,last⟩,by simp [k,n,j],post,kept,
    e'.trans (e.trans err),f'.trans (f.trans ready),(first.append second).append third⟩

theorem release_stage (a : Layout s process) (t : CleanupTargets s) (h : At s exports u 598)
    (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (handler : HandlerArea watch s process) :
    ∃ tr v, ReleaseRun s u exports process old q abi tr v ∧ tr.length = 19 ∧
      At s exports v 654 ∧ Detached s process old q 0 v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.released s exports) 34 (releaseChecks s process old q abi) := by
  obtain ⟨front,w,run,k,point,d,err,ready,first⟩ :=
    before_restore_stage a t h held abi current area handler
  obtain ⟨tail,v,last,j,post,mem,e,f,_,second⟩ :=
    restore_stage point a afterRelease d.saved abi.restore first.loaded area
  refine ⟨_,v,⟨front,tail,w,rfl,run,last⟩,by simp [k,j],post,?_,e.trans err,f.trans ready,first.append second⟩
  rw [mem]; exact d.keep ((QueueFrame.refl _ _ _).push a 649)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
