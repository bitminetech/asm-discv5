import Proofs.Discv5ShellReceiveMacOSX86SelectArgsStage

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

def Loader.prepared (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.allocating s exports).advance s exports afterBitmap.site.image

def prepareChecks (s : Cpu) (process : ProcessView) (old : CancelState)
    (abi : SetABI) (enable : NativeVolatile) (p x y : Val) :=
  setAllocationChecks s process old abi p x y ++ [restoreCheck s process 514 old enable]

theorem to_select_stage (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) (enable : NativeVolatile) (current : LoadedAt s u exports l)
    (area : LoadArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, ToSelect s u exports process old q p x abi enable tr v ∧ tr.length = 29 ∧
      At s exports v 547 ∧ ReadySet s process old q p x v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      stackRequest .select v = waitSet p x q.fd.toBitVec ∧
      Stage watch s exports u v l (l.prepared s exports) 44
        (prepareChecks s process old abi enable p x q.fd.toBitVec) := by
  obtain ⟨front,w,run,n,point,ready,e,f,g,lead⟩ :=
    set_run_stage a t h held fd b space abi current area heap
  obtain ⟨mid,z,call,k,site,mem,err,flags,tick,middle⟩ :=
    restore_stage point a afterBitmap ready.queue.saved enable lead.loaded area
  have data : ReadySet s process old q p x z.mem := by rw [mem];exact ready.push a space 523
  obtain ⟨tail,v,j,body,post,same,code,word,args⟩ := select_args a site data b (tick.trans g)
  have last := Stage.fromBlock (select_block site) a.outside area middle.loaded body j
    (by rw [same];exact Preserves.refl _ _ _) (fun _ => select_data site.live) site.stack
  exact ⟨_,v,⟨front,mid,tail,w,z,rfl,run,call,body⟩,by simp [n,k,j],post,by rw [same];exact data,
    code.trans (err.trans e),word.trans (flags.trans f),args,(lead.append middle).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
