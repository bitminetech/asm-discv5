import Proofs.Discv5ShellReceiveMacOSArm64Unlink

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

open Cleanup (DirectRun CloseResult)

def child (base : Address) (s : State) :=
  (linkedProgram base).evalInst (.bl LocalCall.cleanup.displacement) s

theorem child_call (h : Active c s) (pc : s.pc = sitePC c.base 154)
    (arg : s.readReg64 .x0 = c.sp + 208) :
    let u := child c.base s
    Segment c.base c.stop s [observe (.bl LocalCall.cleanup.displacement) s] u ∧
      Cleanup.Entry c u ∧ u.pc = sitePC c.base 223 ∧ u.readReg64 .lr = sitePC c.base 155 ∧
      u.sp = s.sp ∧ u.mem = s.mem ∧ u.readReg64 .x0 = c.sp+208 ∧ Kept s u ∧
      u.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  let i := LocalCall.cleanup.slot
  obtain ⟨run,call,link,sp,mem,live,first,_⟩ :=
    local_call .cleanup c.base c.stop s pc h.live (pc ▸ h.loans.idle.outside i) h.loans.idle.image
  have ret : LocalCall.link c.base .cleanup = sitePC c.base 155 := by
    change c.base + 616#64 + 4 = _
    rw [BitVec.add_assoc]; rfl
  exact ⟨run,⟨h.loans.idle.image,h.loans.imports,h.slide,h.loans.idle.outside,live.trans h.live⟩,
    call,link.trans ret,sp,mem,first.trans arg,⟨rfl,rfl,rfl⟩,rfl,rfl⟩

structure CloseSpace (c : Context) (m : Memory) : Prop where
  queue : m.canRead (c.sp+208) 4 = true
  bitmap : m.canRead (c.sp+264) 8 = true
  empty : m.read64 (c.sp+264) = 0

def LocalRun (c : Context) (s : State) (abi : ABICompletion) (r : CloseResult)
    (tr : List Observation) (t : State) :=
  ∃ tail, tr = [observe (.bl LocalCall.cleanup.displacement) s] ++ tail ∧
    Segment c.base c.stop s [observe (.bl LocalCall.cleanup.displacement) s] (child c.base s) ∧
    Cleanup.descriptor (child c.base s) = s.mem.read32 (c.sp+208) ∧
    DirectRun c (child c.base s) abi r tail t

theorem close_direct (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 154)
    (arg : s.readReg64 .x0 = c.sp+208) (buf : CloseSpace c s.mem)
    (abi : ABICompletion) (r : CloseResult) :
    ∃ tr t, LocalRun c s abi r tr t ∧ tr.length = 9 ∧ Active c t ∧ t.pc = sitePC c.base 155 ∧
      Kept s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.mem = s.mem.write32 c.process.errnoAddress r.errno := by
  obtain ⟨run,entry,start,ret,sp,mem,ptr,kept,count,error⟩ := child_call h pc arg
  let u := child c.base s
  have addr : u.readReg64 .x0 + 56 = c.sp+264 := by
    rw [show u.readReg64 .x0 = _ from ptr, BitVec.add_assoc]; rfl
  have bitmap : u.mem.canRead (u.readReg64 .x0 + 56) 8 = true := by
    rw [addr,show u.mem = _ from mem]; exact buf.bitmap
  have fd : u.mem.canRead (u.readReg64 .x0) 4 = true := by
    rw [show u.readReg64 .x0 = _ from ptr,show u.mem = _ from mem]; exact buf.queue
  have empty : Cleanup.bitmapWord u = 0 := by
    rw [Cleanup.bitmapWord,addr,show u.mem = _ from mem]; exact buf.empty
  obtain ⟨trace,t,path,n,f,writes⟩ := Cleanup.direct entry start bitmap fd empty abi r
  rw [mem] at writes
  have args : Kept u t := ⟨f.saved 19 (by decide) (by decide),
    f.saved 20 (by decide) (by decide),f.saved 21 (by decide) (by decide)⟩
  have active := h.replace (f.stack.trans sp) (kept.trans args) f.live
    (by rw [writes];exact h.loans.word a.errno _)
  refine ⟨_,t,⟨trace,rfl,run,?_,path⟩,?_,active,f.pc.trans ret,kept.trans args,
    (f.saved 22 (by decide) (by decide)).trans count,(f.saved 23 (by decide) (by decide)).trans error,
    writes⟩
  · rw [Cleanup.descriptor,ptr,mem]
  · simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
