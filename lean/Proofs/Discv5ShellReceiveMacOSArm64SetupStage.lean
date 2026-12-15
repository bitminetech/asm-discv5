import Proofs.Discv5ShellReceiveMacOSArm64EnableStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

def Loader.setup (l : Loader) (c : Context) :=
  ((l.acquire c).advance c Service.thread.image).advance c Service.enableTimer.image

def setupChecks (c : Context) (old : CancelState) (abi : SetupABI) (r : QueueOutput) :=
  queueChecks c old abi.acquire r ++ [threadCheck c abi.thread,enableCheck c old abi.enable]

theorem setup_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp+224) 4 = true) (frame : s.mem.canWrite c.sp 272 = true)
    (area : ThreadArea c s.mem) (old : CancelState) (abi : SetupABI)
    (r : QueueOutput) {q : Queue} (opened : r.opened q)
    (current : LoadedAt c s l) (load : LoadArea watch c) (handler : HandlerArea watch c) :
    ∃ trace t, SetupRun c s old abi r trace t ∧ trace.length = 31 ∧ Callable c s t old r ∧
      Stage watch c s t l (l.setup c) 63 (setupChecks c old abi r) := by
  obtain ⟨a₁,v,path,n,f,first⟩ := acquire_stage a h pc read old abi.acquire r current load
  have site := f.pc
  rw [queueDest,QueueOutput.nonnegative opened] at site
  have grant : v.mem.canWrite c.sp 272 = true := by
    rw [f.memory]; exact ((queue_changes c s old r).writable _ _).trans frame
  obtain ⟨b,u,call,m,k,dest,args,tick,store,thread,writable⟩ :=
    thread_run a f.active site grant abi.thread
  have mode := preserve_mode f.mode _ store
  have saved := saved_trans f.saved (descriptor_saved f.active k _ store)
  have memory : u.mem = storedQueue c s old r := by rw [store,f.memory,f.value]; rfl
  have diff : Changes (localWrite c) s.mem u.mem := by rw [memory]; exact stored_changes ..
  obtain ⟨loans,prev⟩ := area.keep diff
  obtain ⟨d,t,run,j,active,endPC,kept,due,mem,access⟩ :=
    enable k a dest (loans.grant thread) thread mode writable abi.enable
  have self := call.stage a f.active site grant first.loaded load
  have last := run.stage k a dest (loans.grant thread) thread mode writable self.loaded load handler
  refine ⟨_,t,⟨a₁,b,d,v,u,rfl,path,call,run⟩,?_,⟨active,endPC,
    saved_trans saved (install_saved k active area.apart mem),
    (f.args.trans args).trans kept,(due.trans tick).trans f.due,access,?_,?_,?_,?_⟩,
    (first.append self).append last⟩
  · simp [n,m,j]
  · rw [mem,linkedMemory]
    refine (link_word area.apart _ _ 208 (by decide)).trans ?_
    rw [store,f.value]; exact read_errno_write _ _ _
  · rw [mem,linkedMemory]
    exact (link_word area.apart _ _ 224 (by decide)).trans mode.value
  · rw [mem,memory]
  · rw [← prev,mem]; exact linked_handler area.apart _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
