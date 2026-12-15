import Proofs.Discv5ShellReceiveMacOSArm64Installed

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

def beforeHead (sp thread routine : Address) (m : Memory) :=
  let a := m.write64 (atOffset sp 256) thread
  let b := a.write64 (atOffset sp 264) 0
  let d := b.write64 (atOffset sp 232) routine
  d.write64 (atOffset sp 240) (atOffset sp 208)

theorem prior_head {sp thread : Address} (h : ThreadApart sp (thread+8))
    (routine : Address) (m : Memory) :
    (beforeHead sp thread routine m).read64 (thread+8) = m.read64 (thread+8) := by
  unfold beforeHead
  dsimp only
  rw [h.head _ 240 _ (by decide),h.head _ 232 _ (by decide),
      h.head _ 264 _ (by decide),h.head _ 256 _ (by decide)]

theorem pair_memory (s : State) (base : Address) (pc : s.pc = sitePC base 48) :
    (installPair s).mem =
      beforeHead s.sp (s.readReg64 .x0) (LocalCall.target base .cleanup) s.mem := by
  have ptr : (installArg s).readReg64 (.gpr 9) = LocalCall.target base .cleanup := by
    change s.pc + 4 + 696 = _
    rw [pc]; simp [sitePC,LocalCall.target,BitVec.add_assoc]
  have arg : (installArg s).readReg64 (.gpr 10) = atOffset s.sp 208 := rfl
  rw [mem2,ptr,arg,installClear,set_mem,mem0,installThread,set_mem]
  have shift : s.sp + 232 + 8 = atOffset s.sp 240 := by rw [BitVec.add_assoc]; rfl
  rw [shift]
  rfl

theorem install_final (s : State) :
    (installComplete s).mem = (installWriteHead s).mem := by
  unfold installComplete
  dsimp only
  rw [move_mem]
  rfl

set_option maxHeartbeats 450000 in
theorem install_memory (h : Active c s) (pc : s.pc = sitePC c.base 48) (pthread : Thread c s)
    (thread : s.readReg64 .x0 = c.process.thread) :
    (installComplete s).mem =
      linkMemory c.sp c.process.thread (LocalCall.target c.base .cleanup) s.mem := by
  have free : ThreadApart c.sp (c.process.thread+8) := by rw [← thread]; exact pthread.apart
  have pair := pair_memory s c.base pc
  rw [h.stack,thread] at pair
  have old : (installOld s).readReg64 (.gpr 9) =
      (installPair s).mem.read64 (s.readReg64 .x0 + 8) := rfl
  rw [pair,thread,prior_head free] at old
  rw [install_final,mem6,mem5,mem4,old,pair,thread,h.stack]
  rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
