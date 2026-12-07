import Proofs.Discv5EmitDoneRISCV64RecordLayout

namespace Discv5.EmitDone.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option Elab.async false
set_option maxRecDepth 5000

theorem found_outside {p : Placement} {s t : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (outside : ∀ i < 8, phys ≠ p.physical (foundAddress p s + BitVec.ofNat 64 i)) :
    (copyStart p s t base).mem[phys.toNat]? = t.mem[phys.toNat]? := by
  obtain ⟨span, aligned⟩ := found_grant entry fits
  have contiguous := entry.platform.contiguous (foundAddress p s) (fun i hi => .inr (span i hi)) aligned
  exact patch_word_outside (s := prepared base 21 (afterBranch base t 21))
    (physical := p.physical (foundAddress p s)) (value := foundValue s) (addr := phys)
    (fun i hi => by rw [← contiguous i hi]; exact outside i hi)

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

theorem before_found_byte {p : Placement} {s t : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a)
    (outside : ∀ j < 8, a ≠ foundAddress p s + BitVec.ofNat 64 j) :
    (view p (copyStart p s t base)).byteAt a = (view p t).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply found_outside entry fits
  intro j hj eq
  exact outside j hj (entry.platform.writeDistinct a _ (.inr owned) (.inr ((found_grant entry fits).1 j hj)) eq)

theorem write_found_byte {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (j : Nat) (hj : j < 8) :
    (view p (copyStart p s t base)).byteAt (foundAddress p s + BitVec.ofNat 64 j) = ((foundValue s >>> (8 * j)).setWidth 8) := by
  obtain ⟨span, aligned⟩ := found_grant entry fits
  have exactPhysical := entry.platform.contiguous _ (fun i hi => .inr (span i hi)) aligned j hj
  have fixed := Discv5.Action.RISCV64.patch_word_byte (prepared base 21 (afterBranch base t 21))
    (p.physical (foundAddress p s)) (foundValue s) j hj
  change (((patchWord (prepared base 21 (afterBranch base t 21)) (p.physical (foundAddress p s)) (foundValue s)).mem[
    (p.physical (foundAddress p s + BitVec.ofNat 64 j)).toNat]?).getD 0) = _
  rw [exactPhysical, fixed]
  rfl

private theorem byte_at_index (p : Placement) (s : Machine) (a : Address) (n i : Nat) (inside : i < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[i]? = some ((view p s).byteAt (a + BitVec.ofNat 64 i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes, Discv5.Copy.RISCV64.virtualMemory, view, copyPlacement]
    | succ i =>
      change (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n (a + 1#64))[i]? = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem copied_target {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s t base)
    (copied : CopyReturned p s (copyStart p s t base) u base) (i : Nat) (hi : i < 32) :
    (view p u).byteAt ((payloadRegion p s).base + BitVec.ofNat 64 i) = targetContents p s i := by
  have same := congrArg (fun values : List (BitVec 8) => values[i]?) copied.bytes
  dsimp only at same
  rw [byte_at_index p u (payloadRegion p s).base 32 i hi,
    byte_at_index p (copyStart p s t base) (targetPointer s) 32 i hi] at same
  have owns := Discv5.Action.RISCV64.region_span entry.targetValid (off := 0) (n := 32) (by change 32 ≤ 32; decide)
  have inside : (targetRegion s).Contains (targetPointer s + BitVec.ofNat 64 i) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owns i hi
  exact (Option.some.inj same).trans (read_unchanged entry (prepare_copy entry acted fits).2.frame (.inr (.inr inside)))

end Discv5.EmitDone.RISCV64
