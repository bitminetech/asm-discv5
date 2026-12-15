import Proofs.Discv5ShellReceiveMacOSArm64RegistrationCut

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


def Loader.beforeEnable (l : Loader) (c : Context) :=
  (l.acquire c).advance c Service.thread.image

def beforeEnableChecks (c : Context) (old : CancelState) (abi : SetupABI) (r : QueueOutput) :=
  queueChecks c old abi.acquire r ++ [threadCheck c abi.thread]

theorem enable_arrival (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp+224) 4 = true) (frame : s.mem.canWrite c.sp 272 = true)
    (area : ThreadArea c s.mem) (old : CancelState) (abi : SetupABI)
    (r : QueueOutput) {q : Queue} (opened : r.opened q)
    (current : LoadedAt c s l) (load : LoadArea watch c) (handler : HandlerArea watch c) :
    ∃ u xs dest, Stage watch c s u l (l.beforeEnable c) 40 (beforeEnableChecks c old abi r) ∧
      xs.length ≤ 23 ∧ dest.pc = c.exports (NativeService.common .cancellationState).symbol ∧
      request (.common .cancellationState) dest = .common (.cancelState (cancelWord old) 0) ∧
      dest.mem = Binding.overlay (l.setup c).writes (linkedMemory c (storedQueue c s old r)) ∧
      Binding.Supported (c.base-Linked.base) c.sp (l.setup c).writes ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes (l.beforeEnable c).writes u) xs
        ((l.beforeEnable c).events c Service.enableTimer.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ (l.beforeEnable c).events c Service.enableTimer.image, SafeBoundary watch c.base e) := by
  obtain ⟨_,v,_,_,f,first⟩ := acquire_stage a h pc read old abi.acquire r current load
  have site := f.pc
  rw [queueDest,QueueOutput.nonnegative opened] at site
  have grant : v.mem.canWrite c.sp 272 = true := by
    rw [f.memory]; exact ((queue_changes c s old r).writable _ _).trans frame
  obtain ⟨_,u,call,_,k,dest,_,_,store,thread,writable⟩ :=
    thread_run a f.active site grant abi.thread
  have mode := preserve_mode f.mode _ store
  have memory : u.mem = storedQueue c s old r := by rw [store,f.memory,f.value]; rfl
  have diff : Changes (localWrite c) s.mem u.mem := by rw [memory]; exact stored_changes ..
  obtain ⟨loans,_⟩ := area.keep diff
  have self := call.stage a f.active site grant first.loaded load
  have lead := install_stage k a dest (loans.grant thread) thread mode writable self.loaded load handler
  obtain ⟨_,_,_,post⟩ := install_run k a dest (loans.grant thread) thread mode writable
  obtain ⟨xs,v,len,pc,args,mem,run⟩ :=
    lead.arrive load post.active post.pc Service.enableTimer post.call abi.enable
  rw [post.memory,memory] at mem
  exact ⟨u,xs,v,first.append self,len,pc,args,mem,lead.loaded.support_after Service.enableTimer,run⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
