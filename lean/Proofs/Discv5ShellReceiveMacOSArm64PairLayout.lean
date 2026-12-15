import Proofs.Discv5ShellReceiveMacOSArm64PairRoute
import Proofs.Discv5ShellReceiveMacOSArm64PairRecord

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

theorem poll_work (c : Context) (fd : Address) (m : Memory) :
    Changes (working c) m (pollMemory c.sp fd m) := by
  have first := (working_first c).part 136 4 (by decide)
  have next := (working_first c).part 140 4 (by decide)
  unfold atOffset at first next
  rw [BitVec.add_assoc] at first next
  have h := (Changes.refl (working c) m).word (fd.truncate 32) first
  exact (h.word 1 next).word 1 (working_second c)

theorem poll_word (m : Memory) (sp : Address) (i j : Nat) (v : BitVec 32)
    (left : i+4 ≤ j) (right : j+4 ≤ 272) :
    (m.write32 (atOffset sp j) v).read32 (atOffset sp i) = m.read32 (atOffset sp i) :=
  Discv5.ENREndpoint.ARM64.read32_same _ fun k hk =>
    word_outside _ _ (same_offsets (off := i) (width := 4) (dst := j) (count := 4) sp
      (by omega) right (.inl left) k hk)

structure PollArray (sp socket : Address) (fd : BitVec 32) (m : Memory) : Prop where
  first : m.read32 (sp+200) = socket.truncate 32
  events : m.read32 (sp+204) = 1
  second : m.read32 (sp+208) = fd
  mask : m.read32 (sp+212) = 1

theorem poll_array (a : Area c) (fd : Address) (m : Memory) :
    PollArray c.sp fd (m.read32 (c.sp+208)) (pollMemory c.sp fd m) := by
  let first := m.write32 (c.sp+200) (fd.truncate 32)
  let next := first.write32 (c.sp+204) 1
  exact ⟨(poll_word next c.sp 200 212 1 (by decide) (by decide)).trans
      ((poll_word first c.sp 200 204 1 (by decide) (by decide)).trans (read_errno_write ..)),
    (poll_word next c.sp 204 212 1 (by decide) (by decide)).trans (read_errno_write ..),
    working_word a (poll_work c fd m) 208 (by decide),read_errno_write ..⟩

theorem working_saved (a : Area c) (h : Active c s) (k : Active c t)
    (f : Changes (working c) s.mem t.mem) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n fit
  rw [h.stack]
  exact working_stack a f n (by unfold protectedField; omega)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
