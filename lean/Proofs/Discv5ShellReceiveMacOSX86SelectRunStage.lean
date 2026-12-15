import Proofs.Discv5ShellReceiveMacOSX86SelectRouteStage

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

variable {origin due : Nat} {result : SelectCompletion due origin}

def Loader.selected (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.prepared s exports).advance s exports Site.selectWait.image

def selectChecks (s : Cpu) (process : ProcessView) (old : CancelState) (q : Queue)
    (choice : SetABI) (abi : SelectABI) (p x : Val) (out : SelectOutput result) :=
  prepareChecks s process old choice abi.enable p x q.fd.toBitVec ++
    [selectCheck s process old q p x abi.wait out]

theorem select_run_stage (a : Layout s process) (t : SetTargets s) (targets : Targets s)
    (h : At s exports u 429) (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (zero : u.regs.r14 = 0) (choice : SetABI) (abi : SelectABI) (out : SelectOutput result)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, SelectRun s u exports process old q p x choice abi out tr v ∧ tr.length ≤ 38 ∧
      Held s process old q p v.mem ∧ v.regs.r13 = u.regs.r13 ∧ SelectRoute s exports process v result ∧
      Stage watch s exports u v l (l.selected s exports) 58 (selectChecks s process old q choice abi p x out) := by
  obtain ⟨pre,w,run,k,point,ready,e,f,args,lead⟩ :=
    to_select_stage a t h held fd b space choice abi.enable current area heap
  obtain ⟨safe,keep⟩ := selected_frame (exports := exports) a space ready result
  obtain ⟨call,z,body,n,post⟩ := protected_call point a Site.selectWait _ args abi.wait
    (waitReply s process w.mem p x q.fd.toBitVec out) safe
  have mem : z.mem = selectedMem process (pushed s 547 w.mem) p x q.fd.toBitVec result := post.memory
  have after : AfterSet s process old q p x z.mem := by rw [mem];exact keep
  have native := body.select_stage point a ready space lead.loaded area handler heap
  obtain ⟨tail,v,j,path,same,err,route,last⟩ :=
    select_route_stage a targets post.active after b space (post.ready.trans (f.trans zero)) out post.value mem
      native.loaded area heap
  refine ⟨_,v,⟨pre,call,tail,w,z,rfl,run,ready.push a space 547,body,path⟩,?_,
    by rw [same];exact after.queue,err.trans (post.error.trans e),route,(lead.append native).append last⟩
  simp only [List.length_append];omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
