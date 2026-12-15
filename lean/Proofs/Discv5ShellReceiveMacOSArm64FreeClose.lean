import Proofs.Discv5ShellReceiveMacOSArm64FreeCall

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages Image)

namespace Cleanup

variable {c : Timer.Context} {s t u : State}

open Timer (Access Area Invocation)
open Discv5.Bucket.ARM64 (read64_write64)

def closeWrites (c : Timer.Context) (sp a : Address) :=
  Within (sp-16) 16 a ∨ Within c.process.errnoAddress 4 a

theorem free_delta (c : Timer.Context) (s : State) (abi : FreeABI) :
    Changes (closeWrites c s.sp) s.mem (afterFree c s abi) := by
  have start := Timer.weaken (spill_delta s.mem s.sp (s.readReg64 (.gpr 10)) (s.readReg64 .lr))
    (q := closeWrites c s.sp) (fun _ => Or.inl)
  exact start.word abi.errno (a := c.process.errnoAddress) (fun i hi => .inr ⟨i,hi,rfl⟩)

def FreeClose (c : Timer.Context) (s : State) (p : Address) (free : FreeABI) (abi : ABICompletion)
    (r : CloseResult) (trace : List Observation) (t : State) :=
  ∃ front v mid w tail, trace = front ++ mid ++ tail ∧ Segment c.base c.stop s front v ∧
    FreeRun c v p free mid w ∧ FinishRun c w (UInt32.ofBitVec (descriptor s)) abi r tail t

theorem free_close (e : Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (p : Address) (ptr : bitmapWord s = p) (nonnull : p ≠ 0)
    (a : Access c s.mem) (area : Area c) (align : s.spAligned = true)
    (scratch : Scratch c s.mem s.sp) (free : FreeABI) (abi : ABICompletion) (r : CloseResult) :
    ∃ trace t, FreeClose c s p free abi r trace t ∧ trace.length = 15 ∧
      Restored s t ∧ Access c t.mem ∧ Changes (closeWrites c s.sp) s.mem t.mem := by
  obtain ⟨front,v,n,run,f,site,addr,fd⟩ := dispatch e pc bitmap queue
  rw [callbackDest,ptr,if_neg nonnull] at site
  have frame : Scratch c v.mem v.sp := by rw [f.memory,f.stack]; exact scratch
  have aligned : v.spAligned = true := by unfold State.spAligned;rw [f.stack];exact align
  obtain ⟨mid,w,release,k,live,atClose,save,stack,link,descriptorWord,mem,access⟩ :=
    free_run (e.advance f) site (by rw [f.memory];exact a) area aligned frame free
  rw [addr,ptr] at release
  obtain ⟨tail,t,path,j,restored,writes⟩ := finish live atClose _ (descriptorWord.trans fd) abi r
  have result : Restored v t :=
    ⟨save.trans restored.saved,restored.pc.trans link,restored.stack.trans stack,restored.live⟩
  have d : Changes (closeWrites c s.sp) s.mem w.mem := by
    rw [mem,← f.stack,← f.memory]; exact free_delta ..
  refine ⟨_,t,⟨front,v,mid,w,tail,rfl,run,release,path⟩,by simp [n,k,j],
    result.before f,by rw [writes];exact access.word r.errno area.errno,?_⟩
  rw [writes]
  exact d.word r.errno (a := c.process.errnoAddress) (fun i hi => .inr ⟨i,hi,rfl⟩)

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
