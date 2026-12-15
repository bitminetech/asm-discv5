import Proofs.Discv5ShellReceiveMacOSArm64TimerAccess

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

structure InstallSpace (c : Context) (s : State) : Prop where
  thread : s.mem.canWrite (s.sp + 256) 8 = true
  clear : (installCallback s).mem.canWrite (s.sp + 264) 8 = true
  callback : (installArg s).mem.canWrite (s.sp + 232) 8 = true
  arg : (installArg s).mem.canWrite (s.sp + 232 + 8) 8 = true
  readHead : (installPair s).mem.canRead (s.readReg64 .x0 + 8) 8 = true
  saved : (installOld s).mem.canWrite (s.sp + 248) 8 = true
  writeHead : (installHead s).mem.canWrite (s.readReg64 .x0 + 8) 8 = true
  old : (installWriteHead s).mem.canRead (s.sp + 224) 4 = true
  threadOK : Access c (installThread s).mem
  clearOK : Access c (installClear s).mem
  pairOK : Access c (installPair s).mem
  savedOK : Access c (installSaveOld s).mem
  headOK : Access c (installWriteHead s).mem

theorem stored {m t : Memory} (h : Changes (fun _ => True) m t) (a v : Address) :
    Changes (fun _ => True) m (t.write64 a v) := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  exact h.bytes _ (fun _ _ => trivial)


theorem move_mem (s : State) (r : Reg) (v : Address) :
    (s.writeReg64 r v).advancePC.mem = s.mem := by cases r <;> rfl

theorem set_mem (s : State) (m : Memory) : (s.setMem m).advancePC.mem = m := rfl

theorem mem0 (s : State) : (installCallback s).mem = (installThread s).mem := by
  rw [installCallback,move_mem]

theorem mem1 (s : State) : (installArg s).mem = (installClear s).mem := by
  rw [installArg,move_mem]

theorem mem2 (s : State) : (installPair s).mem =
    ((installClear s).mem.write64 (s.sp + 232) ((installArg s).readReg64 (.gpr 9))).write64
      (s.sp + 232 + 8) ((installArg s).readReg64 (.gpr 10)) := by
  rw [installPair,Discv5.Bucket.ARM64.savePair,set_mem,mem1]

theorem mem3 (s : State) : (installOld s).mem = (installPair s).mem := by
  rw [installOld,move_mem]

theorem mem4 (s : State) : (installSaveOld s).mem =
    (installPair s).mem.write64 (s.sp + 248) ((installOld s).readReg64 (.gpr 9)) := by
  rw [installSaveOld,set_mem,mem3]

theorem mem5 (s : State) : (installHead s).mem = (installSaveOld s).mem := by
  rw [installHead,move_mem]

theorem mem6 (s : State) : (installWriteHead s).mem =
    (installHead s).mem.write64 (s.readReg64 .x0 + 8) (s.sp + 232) := by
  rw [installWriteHead,set_mem]

theorem stored_pair (t : State) (p : Address) (l r : Reg) :
    Changes (fun _ => True) t.mem (Discv5.Bucket.ARM64.savePair t p l r).advancePC.mem :=
  stored (stored (Changes.refl _ _) p (t.readReg64 l)) (p+8) (t.readReg64 r)

set_option maxHeartbeats 200000 in
theorem install_changes (s : State) :
    Changes (fun _ => True) s.mem (installPair s).mem ∧
    Changes (fun _ => True) s.mem (installHead s).mem ∧
    Changes (fun _ => True) s.mem (installWriteHead s).mem := by
  have a : Changes (fun _ => True) s.mem (installCallback s).mem :=
    stored (Changes.refl _ s.mem) (s.sp + 256) (s.readReg64 .x0)
  have b : Changes (fun _ => True) s.mem (installArg s).mem :=
    stored a (s.sp + 264) 0
  have e : Changes (fun _ => True) s.mem (installPair s).mem :=
    b.trans (stored_pair (installArg s) (s.sp+232) (.gpr 9) (.gpr 10))
  have f : Changes (fun _ => True) s.mem (installHead s).mem := by
    rw [mem5,mem4]; exact stored e _ _
  rw [mem6]; exact ⟨e,f,stored f _ _⟩

set_option maxHeartbeats 600000 in
theorem install_space (h : Active c s) (a : Area c) (pthread : Thread c s)
    (writable : s.mem.canWrite c.sp 272 = true)
    (cancel : s.mem.canRead (c.sp + 224) 4 = true) : InstallSpace c s := by
  have frame (off n : Nat) (k : off+n ≤ 272) :
      WritableSpan c.base (s.sp + BitVec.ofNat 64 off) n := by
    rw [h.stack]; exact a.frame.subspan off n k
  have begin : Access c s.mem := ⟨h.loans,writable⟩
  have first : Access c (installThread s).mem :=
    begin.store (s.readReg64 .x0) (frame 256 8 (by decide))
  have clear : Access c (installClear s).mem :=
    first.store 0 (frame 264 8 (by decide))
  have pair : Access c (installPair s).mem := by
    rw [mem2]
    exact clear.storePair ((installArg s).readReg64 (.gpr 9)) ((installArg s).readReg64 (.gpr 10))
      (frame 232 16 (by decide))
  have save : Access c (installSaveOld s).mem := by
    rw [mem4]
    exact pair.store ((installOld s).readReg64 (.gpr 9)) (frame 248 8 (by decide))
  have last : Access c (installWriteHead s).mem := by
    rw [mem6,mem5]
    exact save.store (s.sp + 232) pthread.space
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,first,clear,pair,save,last⟩
  · rw [h.stack]; exact begin.part 256 8 (by decide)
  · rw [mem0,h.stack]; exact first.part 264 8 (by decide)
  · rw [mem1,h.stack]; exact clear.part 232 8 (by decide)
  · rw [mem1,h.stack,BitVec.add_assoc]; exact clear.part 240 8 (by decide)
  · exact (install_changes s).1.readable _ _ pthread.read
  · rw [mem3,h.stack]; exact pair.part 248 8 (by decide)
  · exact ((install_changes s).2.1.writable _ _).trans pthread.write
  · rw [h.stack]; exact (install_changes s).2.2.readable _ _ cancel

end Timer

end Discv5.ShellReceive.MacOS.ARM64
