import Proofs.Discv5ShellReceiveMacOSArm64HeapSpace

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

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)

def HeapRelease (c : Context) (s : State) (old : CancelState) (q : Queue) (p : Address)
    (free : FreeABI) (abi : ReleaseABI) (trace : List Observation) (t : State) :=
  ∃ front v path tail w last,
    trace = front ++ path ++ tail ++ last ∧ GuardRun releaseGuard c s old abi.guard front v ∧
    Segment c.base c.stop v path (closeReady v) ∧
    (closeReady v).mem.read64 (c.process.thread+8) = q.previousHandler.toBitVec ∧
    (closeReady v).mem.read32 (c.sp+208) = q.fd.toBitVec.truncate 32 ∧
    LocalFree c (closeReady v) p free abi.close abi.result tail w ∧
    RestoreRun c w old abi.restore last t

theorem heap_mode (a : Area c) (space : HeapSpace c m old q p)
    (changes : Changes (closeWrites c c.sp) (unlinked c m) t.mem) : SavedMode c t old := by
  refine ⟨changes.readable _ _ ((unlink_effect c m).readable _ _ space.readable),?_⟩
  exact (Discv5.ENREndpoint.ARM64.read32_same _ (close_outside a changes 224 4 (by decide))).trans
    ((space.free.slot32 m 224 _ (by decide)).trans space.mode)

theorem heap_saved (a : Area c) (h : Active c s) (k : Active c t)
    (space : HeapSpace c s.mem old q p)
    (changes : Changes (closeWrites c c.sp) (unlinked c s.mem) t.mem) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro off fit
  rw [h.stack]
  exact (same_word (close_outside a changes off 8 (by omega))).trans
    (space.free.stack s.mem off _ (by omega))

theorem heap_release (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : HeapSpace c s.mem old q p) (free : FreeABI) (abi : ReleaseABI) :
    ∃ tr t, HeapRelease c s old q p free abi tr t ∧ tr.length = 32 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ SavedFrame s t ∧ Kept s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Changes (closeWrites c c.sp) (unlinked c s.mem) t.mem := by
  obtain ⟨front,v,run,n,active,site,f,count,err⟩ := guard_run releaseGuard h pc old abi.guard
  obtain ⟨path,k,pop,awake,atCall,arg,args,ready,code,writes⟩ :=
    unlink_run active site (by rw [f.memory]; exact space.pop)
  rw [f.memory] at writes
  obtain ⟨buf,fd,oldHead⟩ := space.unlink
  rw [← writes] at buf fd oldHead
  obtain ⟨tail,w,body,j,ok,restorePC,kept,flags,value,changes⟩ :=
    local_free a awake atCall arg buf free abi.close abi.result
  rw [writes] at changes
  have mode := heap_mode a space (t := w) changes
  obtain ⟨last,t,back,l,act,dest,frame,final,error⟩ := restore ok mode restorePC abi.restore
  have delta : Changes (closeWrites c c.sp) (unlinked c s.mem) t.mem := by rw [frame.memory]; exact changes
  refine ⟨_,t,⟨front,v,path,tail,w,last,rfl,run,pop,oldHead,fd,body,back⟩,?_,act,dest,
    heap_saved a h act space delta,((f.args.trans args).trans kept).trans frame.args,
    final.trans (flags.trans (ready.trans count)),error.trans (value.trans (code.trans err)),delta⟩
  simp [n,k,j,l]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
