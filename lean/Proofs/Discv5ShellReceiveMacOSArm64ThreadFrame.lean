import Proofs.Discv5ShellReceiveMacOSArm64InstallRun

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

def localWrite (c : Context) (a : Address) :=
  Within c.sp 272 a ∨ Within c.process.errnoAddress 4 a

structure ThreadArea (c : Context) (m : Memory) : Prop where
  space : WritableSpan c.base (c.process.thread+8) 8
  readable : m.canRead (c.process.thread+8) 8 = true
  writable : m.canWrite (c.process.thread+8) 8 = true
  separate : ∀ i < 8, ¬localWrite c (c.process.thread+8+BitVec.ofNat 64 i)

theorem ThreadArea.apart {m : Memory} (e : ThreadArea c m) :
    ThreadApart c.sp (c.process.thread+8) := by
  intro j hj i hi eq
  exact e.separate i hi (.inl ⟨j,hj,eq⟩)

theorem ThreadArea.keep {m n : Memory} (e : ThreadArea c m) (changes : Changes (localWrite c) m n) :
    ThreadArea c n ∧ n.read64 (c.process.thread+8) = m.read64 (c.process.thread+8) :=
  ⟨⟨e.space,changes.readable _ _ e.readable,(changes.writable _ _).trans e.writable,e.separate⟩,
   same_word fun i hi => changes.cells _ (e.separate i hi)⟩

theorem ThreadArea.grant (e : ThreadArea c s.mem) (thread : s.readReg64 .x0 = c.process.thread) :
    Thread c s := by
  constructor <;> rw [thread]
  · exact e.readable
  · exact e.writable
  · exact e.space
  · exact e.apart

theorem local_stack (c : Context) : Changes.Allows (localWrite c) c.sp 272 :=
  fun i hi => .inl ⟨i,hi,rfl⟩

theorem local_errno (c : Context) : Changes.Allows (localWrite c) c.process.errnoAddress 4 :=
  fun i hi => .inr ⟨i,hi,rfl⟩

theorem queue_changes (c : Context) (s : State) (old : CancelState) (r : QueueOutput) :
    Changes (localWrite c) s.mem (queueMemory c s old r) :=
  ((Changes.refl _ _).word _ ((local_stack c).part 224 4 (by decide))).word _ (local_errno c)

def storedQueue (c : Context) (s : State) (old : CancelState) (r : QueueOutput) :=
  (queueMemory c s old r).write32 (c.sp+208) (r.value.truncate 32)

theorem stored_changes (c : Context) (s : State) (old : CancelState) (r : QueueOutput) :
    Changes (localWrite c) s.mem (storedQueue c s old r) :=
  (queue_changes c s old r).word _ ((local_stack c).part 208 4 (by decide))

theorem saved_trans (x : SavedFrame s t) (y : SavedFrame t u) : SavedFrame s u := by
  refine ⟨y.1.trans x.1,fun n hn => ?_⟩
  have step := y.2 n hn
  rw [x.1] at step
  exact step.trans (x.2 n hn)

theorem descriptor_saved (h : Active c s) (k : Active c t)
    (v : BitVec 32) (store : t.mem = s.mem.write32 (c.sp+208) v) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n hn
  rw [h.stack,store]
  apply same_word
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact word_outside _ _ (stack_separation c.sp (off := 208) (by omega) (by decide) (by decide))

theorem install_saved (h : Active c s) (k : Active c t)
    (free : ThreadApart c.sp (c.process.thread+8)) (writes : t.mem = linkedMemory c s.mem) :
    SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n hn
  rw [h.stack,writes]
  exact link_saved free _ _ n (by omega)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
