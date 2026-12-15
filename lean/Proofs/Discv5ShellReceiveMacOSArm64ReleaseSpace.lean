import Proofs.Discv5ShellReceiveMacOSArm64ReleaseGuard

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

structure ReleaseSpace (c : Context) (m : Memory) (old : CancelState) (q : Queue) : Prop where
  pop : PopSpace c m
  close : CloseSpace c m
  free : ThreadApart c.sp (c.process.thread+8)
  tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4
  readable : m.canRead (c.sp+224) 4 = true
  mode : m.read32 (c.sp+224) = (cancelWord old).toBitVec
  fd : m.read32 (c.sp+208) = q.fd.toBitVec.truncate 32
  previous : m.read64 (c.sp+248) = q.previousHandler.toBitVec
  current : m.read64 (c.process.thread+8) = q.handler.toBitVec

variable {old : CancelState} {q : Queue} {m : Memory}

theorem ReleaseSpace.unlinked (r : ReleaseSpace c m old q) :
    CloseSpace c (Timer.unlinked c m) ∧
      (Timer.unlinked c m).read32 (c.sp+208) = q.fd.toBitVec.truncate 32 ∧
      (Timer.unlinked c m).read64 (c.process.thread+8) = q.previousHandler.toBitVec := by
  unfold Timer.unlinked
  exact ⟨⟨Access.read_after_store _ _ _ r.close.queue,Access.read_after_store _ _ _ r.close.bitmap,
    (r.free.stack _ 264 _ (by decide)).trans r.close.empty⟩,
    (r.free.slot32 _ 208 _ (by decide)).trans r.fd,(read64_write64 ..).trans r.previous⟩

def released (c : Context) (m : Memory) (r : Cleanup.CloseResult) :=
  (unlinked c m).write32 c.process.errnoAddress r.errno

theorem released_mode (a : Area c) (e : ReleaseSpace c s.mem old q)
    (r : Cleanup.CloseResult) (mem : t.mem = released c s.mem r) : SavedMode c t old := by
  constructor <;> rw [mem,released]
  · exact readable_word (Access.read_after_store _ _ _ e.readable) _ _
  · have prior : (unlinked c s.mem).read32 (c.sp+224) = (cancelWord old).toBitVec :=
      (e.free.slot32 _ 224 _ (by decide)).trans e.mode
    refine (Discv5.ENREndpoint.ARM64.read32_same _ ?_).trans prior
    intro j hj
    apply word_outside
    have space := a.tls (224+j) (by omega)
    rw [BitVec.ofNat_add] at space
    rw [BitVec.add_assoc]; exact space

theorem released_head (e : ReleaseSpace c m old q) (r : Cleanup.CloseResult) :
    (released c m r).read64 (c.process.thread+8) = q.previousHandler.toBitVec := by
  refine Eq.trans (same_word ?_) e.unlinked.2.2
  exact fun i hi => word_outside _ _ (e.tls i hi)

theorem released_saved (a : Area c) (h : Active c s) (k : Active c t)
    (e : ReleaseSpace c s.mem old q) (r : Cleanup.CloseResult)
    (mem : t.mem = released c s.mem r) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n hn
  rw [h.stack,mem,released]
  refine Eq.trans (same_word ?_) (e.free.stack s.mem n (s.mem.read64 (c.sp+248)) (by omega))
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact word_outside _ _ (a.tls _ (by omega))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
