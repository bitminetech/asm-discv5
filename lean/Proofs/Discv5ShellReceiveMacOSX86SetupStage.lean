import Proofs.Discv5ShellReceiveMacOSX86EnableStage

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

def Loader.installed (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.acquire s exports).advance s exports Site.thread.image

def Loader.setup (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.installed s exports).advance s exports afterInstall.site.image

def installChecks (s : Cpu) (p : ProcessView) (old : CancelState) (abi : SetupABI) (r : QueueOutput) :=
  queueChecks s p old abi.acquire r ++ [threadCheck s p abi.thread]

def setupChecks (s : Cpu) (p : ProcessView) (old : CancelState) (abi : SetupABI) (r : QueueOutput) :=
  installChecks s p old abi r ++ [restoreCheck s p 185 old abi.enable]

variable {due : Nat} {q : Queue} {r : QueueOutput}

def InstallBody (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (abi : SetupABI) (r : QueueOutput) (xs : List Access) (v : Cpu) :=
  ∃ start get link y z, xs = start ++ get ++ link ∧
    AcquireRun s u exports p old abi.acquire r start y ∧
    ThreadRun s y exports p abi.thread get z ∧ Segment s.rip (continuation s) z link v

theorem installed_stage (a : Layout s p) (d : Decision s exports c u)
    (mode : waitPlan s c = .timer due) (valid : canonical (s.rip+664) = true)
    (old : CancelState) (abi : SetupABI) (opened : r.opened q) (loc : Location s p q)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (handler : HandlerArea watch s p) :
    ∃ tr v, InstallBody s u exports p old abi r tr v ∧ tr.length = 22 ∧
      At s exports v 185 ∧ v.regs.r15.toNat = due ∧ Held s p old q 0 v.mem ∧
      Stage watch s exports u v l (l.installed s exports) 37 (installChecks s p old abi r) := by
  obtain ⟨start,y,run,n,point,tick,value,mem,first⟩ :=
    acquire_stage a d mode valid old abi.acquire r current area
  have saved : SavedMode s old y.mem := by rw [mem];exact acquired_mode a u old r
  rw [QueueOutput.ok opened] at point
  have fd : Value.trunc .d y.regs.rax = q.fd.toBitVec := by rw [value,opened.1]
  obtain ⟨get,z,call,k,thread,store,self,t,second⟩ :=
    thread_stage point a fd abi.thread first.loaded area
  obtain ⟨link,v,len,path,post,write,t'⟩ := install thread a self
  have last := install_stage thread a self second.loaded area handler
  obtain ⟨_,count,ref⟩ := (install_block a thread).run a.outside
  rw [cleanup_installation z thread.live] at ref
  have eq := (Retired.same_length (step := LinkedStep s.rip (continuation s))
    linked_unique ref.block path.block (count.trans len.symm)).2
  rw [eq] at last
  have prev : y.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec := by
    rw [mem,acquired_head a d loc.initial,loc.prev]
  refine ⟨_,v,⟨start,get,link,y,z,rfl,run,call,path⟩,by simp [n,k,len],post,
    by rw [t',t,tick],?_,(first.append second).append last⟩
  rw [write,store]; exact held_installed a opened saved loc.pos prev

theorem setup_stage (a : Layout s p) (d : Decision s exports c u)
    (mode : waitPlan s c = .timer due) (valid : canonical (s.rip+664) = true)
    (old : CancelState) (abi : SetupABI) (opened : r.opened q) (loc : Location s p q)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (handler : HandlerArea watch s p) :
    ∃ start w tail v, InstallBody s u exports p old abi r start w ∧
      RestoreRun s w exports p afterInstall old abi.enable tail v ∧
      (start ++ tail).length = 26 ∧ At s exports v 199 ∧ v.regs.r15.toNat = due ∧
      Held s p old q 0 v.mem ∧
      Stage watch s exports u v l (l.setup s exports) 46 (setupChecks s p old abi r) := by
  obtain ⟨start,w,run,n,point,tick,held,first⟩ :=
    installed_stage a d mode valid old abi opened loc current area handler
  obtain ⟨tail,v,call,k,post,mem,_,_,t,last⟩ :=
    restore_stage point a afterInstall held.saved abi.enable first.loaded area
  refine ⟨start,w,tail,v,run,call,by simp [n,k],post,by rw [t,tick],?_,first.append last⟩
  rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push a 194)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
