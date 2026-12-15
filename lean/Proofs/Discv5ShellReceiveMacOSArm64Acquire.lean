import Proofs.Discv5ShellReceiveMacOSArm64TimerIdle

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

structure QueueABI where
  disable : ABICompletion
  openQueue : ABICompletion

def AcquireRun (c : Context) (s : State) (old : CancelState) (abi : QueueABI)
    (r : QueueOutput) (tr : List Observation) (t : State) : Prop :=
  ∃ front u tail, tr = front ++ tail ∧ DisableRun c s old abi.disable front u ∧
    QueueRun c u r abi.openQueue tail t

def queueMemory (c : Context) (s : State) (old : CancelState) (r : QueueOutput) :=
  (s.mem.write32 (c.sp + 224) (cancelWord old).toBitVec).write32 c.process.errnoAddress r.errno.toBitVec

theorem saved_mode (a : Area c) (read : s.mem.canRead (c.sp + 224) 4 = true)
    (old : CancelState) (r : QueueOutput) (mem : t.mem = queueMemory c s old r) :
    SavedMode c t old := by
  constructor <;> rw [mem,queueMemory]
  · exact readable_word (readable_word read _ _) _ _
  · refine Eq.trans (Discv5.ENREndpoint.ARM64.read32_same _ ?_) (read_errno_write s.mem (c.sp + 224) _)
    intro k hk
    apply word_outside
    have outside := a.tls (224+k) (by omega)
    rw [BitVec.ofNat_add] at outside
    rw [BitVec.add_assoc]
    exact outside

theorem queue_saved (a : Area c) (h : Active c s) (k : Active c t)
    (old : CancelState) (r : QueueOutput) (mem : t.mem = queueMemory c s old r) :
    SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n hn
  rw [mem,queueMemory,h.stack]
  apply same_word
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have small : n+i < 64 := by omega
  refine (word_outside _ _ (a.tls (n+i) (by omega))).trans ?_
  exact word_outside _ _ (stack_separation c.sp (off := 224) small (by decide) (by decide))

structure Acquired (c : Context) (s t : State) (old : CancelState) (r : QueueOutput) : Prop where
  active : Active c t
  pc : t.pc = sitePC c.base (queueDest r)
  saved : SavedFrame s t
  args : Kept s t
  due : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  mode : SavedMode c t old
  value : t.readReg64 .x0 = r.value
  errno : t.mem.read32 c.process.errnoAddress = r.errno.toBitVec
  memory : t.mem = queueMemory c s old r

theorem acquire (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp + 224) 4 = true) (old : CancelState) (abi : QueueABI)
    (r : QueueOutput) :
    ∃ tr t, AcquireRun c s old abi r tr t ∧ tr.length = 11 ∧ Acquired c s t old r := by
  obtain ⟨front,v,path,m,active,site,kept,tick,mem⟩ := disable a h pc old abi.disable
  obtain ⟨tail,t,run,n,last,dest,args,due,writes,val⟩ := queue_call a active site r abi.openQueue
  rw [mem] at writes
  refine ⟨_,t,⟨front,v,tail,rfl,path,run⟩,?_,last,dest,queue_saved a h last old r writes,
    kept.trans args,due.trans tick,saved_mode a read old r writes,val,?_,writes⟩
  · simp [m,n]
  · rw [writes,read_errno_write]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
