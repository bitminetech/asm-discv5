import Proofs.Discv5ShellReceiveARM64WindowsFetch
import Proofs.Discv5ZeroARM64Memory
import Proofs.Discv5BucketARM64Memory
import Proofs.Discv5ShellReceiveARM64LinuxMemory

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline

theorem frame_same_memory {owner s t : State} (same : s.mem = t.mem)
    (stable : Frame owner s) : Frame owner t := by
  simpa [Frame, ← same] using stable

theorem event_contains {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (offset width : Nat)
    (fits : offset + width ≤ eventCapacity) {i : Nat} (inside : i < width) :
    (event owner).Contains ((event owner).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in (entry.regionsValid _ (by simp [ownerWrites]))
  change offset + i < eventCapacity
  omega

theorem event_writes {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (offset width : Nat) (fits : offset + width ≤ eventCapacity) :
    Writes owner s ((event owner).base + BitVec.ofNat 64 offset) width := by
  have owned : event owner ∈ ownerWrites owner := by simp [ownerWrites]
  refine ⟨fun i inside => ⟨event owner, owned, event_contains entry offset width fits inside⟩, ?_⟩
  have grant := entry.writes _ owned
  let addr := (event owner).base + BitVec.ofNat 64 offset
  have same (p : Option Perm → Bool) (a : Address) (n : Nat) :
      s.mem.allPerm p a n = owner.mem.allPerm p a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm, stable.2.1, ih]
  unfold Memory.canWrite at grant ⊢
  rw [same]
  have split : (event owner).size = offset + (width + ((event owner).size - offset - width)) := by
    change (event owner).size = _
    change offset + width ≤ (event owner).size at fits
    omega
  rw [split, Discv5.Zero.ARM64.allPerm_split (p := offset)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

theorem frame_write64 {owner s : State} (stable : Frame owner s)
    (address value : Address) (owned : InLoan (ownerWrites owner) address 8) :
    Frame owner (s.setMem (s.mem.write64 address value)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    change (s.mem.write64 address value).cells a = _
    rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ (by
      rintro ⟨i, fits, rfl⟩
      obtain ⟨region, member, covers⟩ := owned i fits
      exact outside region member covers)]
    exact stable.1 a outside
  · intro a
    change (s.mem.write64 address value).perm a = _
    rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
    exact stable.2.1 a
  · intro a n permitted
    exact Discv5.ShellReceive.ARM64.Linux.word_readable _ _ _ _ _ (stable.2.2 a n permitted)

theorem frame_write8 {owner s : State} (stable : Frame owner s)
    (address : Address) (value : BitVec 8) (owned : InLoan (ownerWrites owner) address 1) :
    Frame owner (s.setMem (s.mem.write8 address value)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    change (s.mem.write8 address value).cells a = _
    have apart : a ≠ address := by
      intro same
      obtain ⟨region, member, covers⟩ := owned 0 (by decide)
      exact outside region member (by simpa [same] using covers)
    have untouched := Discv5.Copy.ARM64.writeBytes_outside s.mem address a [value] (by
      rintro ⟨i, fit, same⟩
      exact apart (by simpa [show i = 0 by simpa using fit] using same))
    exact untouched.trans (stable.1 a outside)
  · intro a
    change (s.mem.write8 address value).perm a = _
    rw [Discv5.StoreBE.ARM64.write8_perm]
    exact stable.2.1 a
  · intro a n permitted
    exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ (stable.2.2 a n permitted)

theorem stack_reads {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (offset width : Nat) (fits : offset + width ≤ (stack owner).size) :
    Reads owner s ((stack owner).base + BitVec.ofNat 64 offset) width := by
  have valid := entry.regionsValid (stack owner) (by simp [ownerWrites])
  refine ⟨?_, stable.2.2 _ _ ?_⟩
  · intro j inside
    refine ⟨stack owner, by simp [ownerReads], ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.ARM64.offset_in valid (by omega)
  · have permitted := entry.reads (stack owner) (by simp)
    have split : (stack owner).size = offset + (width + ((stack owner).size - offset - width)) := by omega
    rw [split, Discv5.Copy.ARM64.canRead_split (p := offset)] at permitted
    have tail := (Bool.and_eq_true_iff.mp permitted).2
    rw [Discv5.Copy.ARM64.canRead_split (p := width)] at tail
    exact (Bool.and_eq_true_iff.mp tail).1

end Discv5.ShellReceive.ARM64.Windows
