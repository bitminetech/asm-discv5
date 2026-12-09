import Proofs.Discv5WakeupRISCV64ReadInitial
import Proofs.Discv5WakeupRISCV64Prepare

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view stack patch_word_outside)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def TimerByte (p : Placement) (s : Machine) (address : Address) : Prop :=
  (timerDescriptor s).Contains address ∨ (timerState p s).Contains address

theorem pushed_timer_byte {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (save : Saved) (values : SavedValues s) (current : Machine)
    {address : Address} (inside : TimerByte p s address) :
    (view p (pushed p base s save values current)).byteAt address = (view p current).byteAt address := by
  obtain ⟨span, aligned⟩ := saved_span entry save
  have separate : ∀ i < 8, p.physical address ≠ p.physical (save.address s) + BitVec.ofNat 64 i := by
    intro i hi
    rw [← entry.platform.contiguous (save.address s) (fun j hj => .inl (span j hj)) aligned i hi]
    exact entry.platform.stackBlind address (save.address s + BitVec.ofNat 64 i)
      (inside.elim Or.inl (fun x => Or.inr (Or.inl x))) (span i hi)
  change ((pushed p base s save values current).mem[(p.physical address).toNat]?).getD 0 = _
  change ((Discv5.Bucket.RISCV64.patchWord (prepared base save.spill current)
    (p.physical (save.address s)) (save.value values)).mem[(p.physical address).toNat]?).getD 0 = _
  rw [patch_word_outside separate]
  rfl

theorem prologue_timer_byte {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) {address : Address} (inside : TimerByte p s address) :
    (view p (prologueState p base s values)).byteAt address = (view p s).byteAt address := by
  simp only [prologueState]
  rw [pushed_timer_byte entry, pushed_timer_byte entry, pushed_timer_byte entry, pushed_timer_byte entry]
  all_goals try exact inside
  rfl


def ProtectedByte (p : Placement) (s : Machine) (address : Address) : Prop :=
  (timerDescriptor s).Contains address ∨ (timerState p s).Contains address ∨
    (Discv5.Action.RISCV64.scratchLoan s).Contains address ∨ (outputLoan p s).Contains address

theorem pushed_protected_byte {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (save : Saved) (values : SavedValues s) (current : Machine)
    {address : Address} (inside : ProtectedByte p s address) :
    (view p (pushed p base s save values current)).byteAt address = (view p current).byteAt address := by
  obtain ⟨span, aligned⟩ := saved_span entry save
  have separate : ∀ i < 8, p.physical address ≠ p.physical (save.address s) + BitVec.ofNat 64 i := by
    intro i hi
    rw [← entry.platform.contiguous (save.address s) (fun j hj => .inl (span j hj)) aligned i hi]
    exact entry.platform.stackBlind address (save.address s + BitVec.ofNat 64 i) inside (span i hi)
  change ((pushed p base s save values current).mem[(p.physical address).toNat]?).getD 0 = _
  change ((Discv5.Bucket.RISCV64.patchWord (prepared base save.spill current)
    (p.physical (save.address s)) (save.value values)).mem[(p.physical address).toNat]?).getD 0 = _
  rw [patch_word_outside separate]
  rfl

theorem prologue_protected_byte {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) {address : Address} (inside : ProtectedByte p s address) :
    (view p (prologueState p base s values)).byteAt address = (view p s).byteAt address := by
  simp only [prologueState]
  rw [pushed_protected_byte entry, pushed_protected_byte entry, pushed_protected_byte entry, pushed_protected_byte entry]
  all_goals try exact inside
  rfl

theorem mappedBytes_equal (m n : LinuxMapping) (first : Address) (count : Nat)
    (same : ∀ i < count, m.byteAt (first + BitVec.ofNat 64 i) = n.byteAt (first + BitVec.ofNat 64 i)) :
    mappedBytes m first count = mappedBytes n first count := by
  induction count generalizing first with
  | zero => rfl
  | succ k ih =>
    have low : m.byteAt first = n.byteAt first := by simpa using same 0 (by omega)
    cases k with
    | zero => exact low
    | succ k =>
      unfold mappedBytes
      rw [low, ih]
      intro i fit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)

theorem prologue_timer_word {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) {address : Address}
    (inside : Span (timerDescriptor s) address 8 ∨ Span (timerState p s) address 8) :
    readWord p (prologueState p base s values) address = readWord p s address := by
  unfold readWord Discv5.Action.RISCV64.readWord
  apply mappedBytes_equal
  intro i hi
  apply prologue_timer_byte entry values
  exact inside.elim (fun x => .inl (x i hi)) (fun x => .inr (x i hi))


theorem descriptor_span {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base) :
    Span (timerDescriptor s) (scratch s + 8#64) 8 := by
  simpa [timerDescriptor, stateField] using
    Discv5.Action.RISCV64.region_span entry.descriptorValid (off := 0) (n := 8) (by change 0 + 8 ≤ 8; decide)

theorem timer_word_span {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (offset : Nat) (fits : offset + 8 ≤ 233136 + 32 * 152) :
    Span (timerState p s) (statePointer p s + BitVec.ofNat 64 offset) 8 := by
  exact Discv5.Action.RISCV64.region_span entry.stateValid fits

theorem timer_word_aligned {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (offset : Nat) (fits : offset + 8 ≤ 233136 + 32 * 152)
    (aligned : offset % 8 = 0) : (statePointer p s + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have valid := entry.stateValid
  change (statePointer p s).toNat + (233136 + 32 * 152) ≤ 2^64 at valid
  exact Discv5.Action.RISCV64.aligned_offset (by omega) entry.stateAligned aligned

end Discv5.Wakeup.RISCV64
