import Proofs.Discv5EmitRecordRISCV64RecordLayout

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option Elab.async false
set_option maxRecDepth 5000

theorem length_outside {p : Placement} {s t : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (outside : ∀ i < 8, phys ≠ p.physical (publishedLengthAddress p s + BitVec.ofNat 64 i)) :
    (copyStart p s t base).mem[phys.toNat]? = t.mem[phys.toNat]? := by
  obtain ⟨span, aligned⟩ := length_grant entry fits
  have contiguous := entry.platform.contiguous (publishedLengthAddress p s) (fun i hi => .inr (span i hi)) aligned
  have unchanged := patch_word_outside (s := prepared base 22 (afterBranch base t 22))
    (physical := p.physical (publishedLengthAddress p s)) (value := lengthWord p s) (addr := phys)
    (fun i hi => by rw [← contiguous i hi]; exact outside i hi)
  rw [prepared_branch_mem] at unchanged
  rw [copy_start_mem]
  exact unchanged

theorem copied_stable_byte {p : Placement} {s t u : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base)
    (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a) (outside : ¬(payloadRegion p s).Contains a) :
    (view p u).byteAt a = (view p (copyStart p s t base)).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply copied.outsidePayload
  rintro ⟨b, inside, eq⟩
  have buf := action_in_buffer entry fits (.inl (payload_subset entry fits inside))
  have same := entry.platform.writeDistinct b a (.inr buf) (.inr owned) eq
  exact outside (same ▸ inside)

theorem before_length_byte {p : Placement} {s t : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a)
    (outside : ∀ j < 8, a ≠ publishedLengthAddress p s + BitVec.ofNat 64 j) :
    (view p (copyStart p s t base)).byteAt a = (view p t).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply length_outside entry fits
  intro j hj eq
  exact outside j hj (entry.platform.writeDistinct a _ (.inr owned) (.inr ((length_grant entry fits).1 j hj)) eq)

theorem write_length_byte {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (j : Nat) (hj : j < 8) :
    (view p (copyStart p s t base)).byteAt (publishedLengthAddress p s + BitVec.ofNat 64 j) = ((lengthWord p s >>> (8 * j)).setWidth 8) := by
  obtain ⟨span, aligned⟩ := length_grant entry fits
  have exactPhysical := entry.platform.contiguous _ (fun i hi => .inr (span i hi)) aligned j hj
  have fixed := Discv5.Action.RISCV64.patch_word_byte (prepared base 22 (afterBranch base t 22))
    (p.physical (publishedLengthAddress p s)) (lengthWord p s) j hj
  unfold view
  dsimp only
  rw [copy_start_mem]
  rw [exactPhysical]
  exact congrArg (fun byte : Option (BitVec 8) => byte.getD 0) fixed

theorem byte_at_index (p : Placement) (s : Machine) (a : Address) (n i : Nat) (inside : i < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[i]? = some ((view p s).byteAt (a + BitVec.ofNat 64 i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes, Discv5.Copy.RISCV64.virtualMemory, view, copyPlacement]
    | succ i =>
      change (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n (a + 1#64))[i]? = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem copied_encoding_byte {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s t base)
    (copied : CopyReturned p s (copyStart p s t base) u base) (i : Nat) (hi : i < cachedLength p s) :
    (view p u).byteAt ((payloadRegion p s).base + BitVec.ofNat 64 i) = (view p s).byteAt ((input p s).base + BitVec.ofNat 64 i) := by
  have same := congrArg (fun values : List (BitVec 8) => values[i]?) copied.bytes
  dsimp only at same
  rw [byte_at_index p u (payloadRegion p s).base (cachedLength p s) i hi,
    byte_at_index p (copyStart p s t base) (input p s).base (cachedLength p s) i hi] at same
  have owns := Discv5.Action.RISCV64.region_span entry.inputValid (off := 0) (n := cachedLength p s) (by simp [input])
  have inside : (input p s).Contains ((input p s).base + BitVec.ofNat 64 i) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owns i hi
  exact (Option.some.inj same).trans (read_unchanged entry (prepare_copy entry acted fits).2.frame (.inr (.inr (.inr (.inr inside)))))

end Discv5.EmitRecord.RISCV64
