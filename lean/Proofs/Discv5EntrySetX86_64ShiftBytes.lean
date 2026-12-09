import Proofs.Discv5EntrySetX86_64Bytes

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes writeBytes writeBytes_frame readBytes_length)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem slot_stack_store {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i off : Nat} (fit : i < capacity) (inside : off < slotSize)
    (addr value : Address) (n : Nat) (span : Span (stack s) addr n) :
    slotByte s (m.writeN addr value n) i off = slotByte s m i off := by
  have hit := slot_byte_inside entry fit inside
  have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
  unfold slotByte
  rw [writeN_outside]
  intro j hj eq
  exact entry.stackApart (table s) (by simp) _ (eq.symm ▸ span j hj) tableHit

theorem shifted_once_bytes {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i j off : Nat} (ifit : i < capacity) (jfit : j < capacity) (inside : off < slotSize) :
    slotByte s (shiftedOnce s m j) i off =
      if i = j then slotByte s m (j-1) off else slotByte s m i off := by
  have ws : Span (stack s) (frame s+8#64) 8 := workspace_span entry (off:=8) (by decide)
  have link : Span (stack s) (stack s).base 8 := by
    intro a ha
    exact offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change a < 80; omega)
  unfold shiftedOnce
  rw [slot_stack_store entry _ ifit inside _ _ _ ws]
  by_cases same : i = j
  · subst i
    rw [if_pos rfl]
    unfold slotByte
    have bound : off < 2^64 := by change off < 96 at inside; omega
    have patch := patch_octet (m.writeN (stack s).base (sitePC s.rip 51) 8)
      (slotAddress s j) 0 (readBytes m (slotAddress s (j-1)) slotSize)
      (by rw [readBytes_length]; change 96 ≤ 2^64; decide) off bound
    simp only [BitVec.add_zero,readBytes_length] at patch
    rw [patch]
    simp only [Nat.zero_le, true_and, Nat.zero_add, inside, if_true, Nat.sub_zero]
    rw [native_octet _ _ _ _ inside]
  · rw [if_neg same]
    unfold slotByte
    rw [writeBytes_frame]
    · simpa only [slotByte] using slot_stack_store entry m ifit inside (stack s).base (sitePC s.rip 51) 8 link
    · intro a ha eq
      rw [readBytes_length] at ha
      have left := slot_byte_inside entry ifit inside
      have right := slot_byte_inside entry jfit ha
      exact separate_slots entry ifit jfit same _ left (eq.symm ▸ right)

theorem shifted_bytes {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i j off : Nat} (ifit : i < capacity) (jfit : j < capacity) (inside : off < slotSize)
    (n : Nat) (bound : n ≤ j) :
    slotByte s (shifted s m j n) i off =
      if j-n < i ∧ i ≤ j then slotByte s m (i-1) off else slotByte s m i off := by
  induction n generalizing m j with
  | zero => simp [shifted]; omega
  | succ n ih =>
    have jp : 0 < j := by omega
    change slotByte s (shifted s (shiftedOnce s m j) (j-1) n) i off = _
    rw [ih _ (by omega) (by omega)]
    by_cases hit : j-(n+1) < i ∧ i ≤ j
    · rw [if_pos hit]
      by_cases top : i = j
      · subst i
        have noMiddle : ¬ (j-1-n < j ∧ j ≤ j-1) := by omega
        rw [if_neg noMiddle,shifted_once_bytes entry m jfit jfit inside,if_pos rfl]
      · have middle : j-1-n < i ∧ i ≤ j-1 := by omega
        rw [if_pos middle,shifted_once_bytes entry m (i:=i-1) (by omega) jfit inside]
        have neq : i-1 ≠ j := by omega
        rw [if_neg neq]
    · rw [if_neg hit]
      have noMiddle : ¬ (j-1-n < i ∧ i ≤ j-1) := by omega
      rw [if_neg noMiddle,shifted_once_bytes entry m ifit jfit inside]
      have neq : i ≠ j := by omega
      rw [if_neg neq]

end Discv5.EntrySet.X86_64
