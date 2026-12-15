import Proofs.Discv5ShellReceiveMacOSArm64ThreadFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ShellReceive (DescriptorTable)

structure SetupABI where
  acquire : QueueABI
  thread : ABICompletion
  enable : ABICompletion

def SetupRun (c : Context) (s : State) (old : CancelState) (abi : SetupABI) (r : QueueOutput)
    (trace : List Observation) (t : State) :=
  ∃ a b d v w, trace = a ++ b ++ d ∧ AcquireRun c s old abi.acquire r a v ∧
    ThreadRun c v abi.thread b w ∧ EnableRun c w old abi.enable d t

structure Callable (c : Context) (s t : State) (old : CancelState) (r : QueueOutput) : Prop where
  active : Active c t
  pc : t.pc = sitePC c.base 60
  saved : SavedFrame s t
  args : Kept s t
  tick : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  access : t.mem.canWrite c.sp 272 = true
  descriptor : t.mem.read32 (c.sp+208) = r.value.truncate 32
  mode : t.mem.read32 (c.sp+224) = (cancelWord old).toBitVec
  memory : t.mem = linkedMemory c (storedQueue c s old r)
  linked : LinkedHandler c.sp c.process.thread (LocalCall.target c.base .cleanup)
    (s.mem.read64 (c.process.thread+8)) t.mem

theorem setup (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp+224) 4 = true) (frame : s.mem.canWrite c.sp 272 = true)
    (area : ThreadArea c s.mem) (old : CancelState) (abi : SetupABI)
    (r : QueueOutput) {q : Queue} (opened : r.opened q) :
    ∃ trace t, SetupRun c s old abi r trace t ∧ trace.length = 31 ∧ Callable c s t old r := by
  obtain ⟨a₁,v,path,n,f⟩ := acquire a h pc read old abi.acquire r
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
  refine ⟨_,t,⟨a₁,b,d,v,u,rfl,path,call,run⟩,?_,active,endPC,
    saved_trans saved (install_saved k active area.apart mem),
    (f.args.trans args).trans kept,(due.trans tick).trans f.due,access,?_,?_,?_,?_⟩
  · simp [n,m,j]
  · rw [mem,linkedMemory]
    refine (link_word area.apart _ _ 208 (by decide)).trans ?_
    rw [store,f.value]; exact read_errno_write _ _ _
  · rw [mem,linkedMemory]
    exact (link_word area.apart _ _ 224 (by decide)).trans mode.value
  · rw [mem,memory]
  · rw [← prev,mem]; exact linked_handler area.apart _ _

structure OwnsQueue (old : CancelState) (table : DescriptorTable) (q : Queue) : Prop where
  disable : Ownership old ⟨.start,table,old,q.previousHandler⟩
    ⟨.disabledForAcquire,table,.disabled,q.previousHandler⟩
  allocate : Ownership old ⟨.disabledForAcquire,table,.disabled,q.previousHandler⟩
    ⟨.allocated q,reserve table q,.disabled,q.previousHandler⟩
  install : Ownership old ⟨.allocated q,reserve table q,.disabled,q.previousHandler⟩
    ⟨.handlerInstalled q,reserve table q,.disabled,q.handler⟩
  enable : Ownership old ⟨.handlerInstalled q,reserve table q,.disabled,q.handler⟩
    ⟨.callable q,reserve table q,old,q.handler⟩

theorem owns_queue (old : CancelState) {table : DescriptorTable} {q : Queue}
    (fresh : Fresh table q) : OwnsQueue old table q :=
  ⟨.disable _ _,.allocate _ _ fresh,.install _ _,.enable _ _⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
