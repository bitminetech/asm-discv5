import Proofs.Discv5PacketEncodeRISCV64Epilogue

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside snapshot)

variable {linked : LinkedImage} {stop : Address}

def DistinctSlots (p : Placement) (s : Machine) : Prop :=
  ∀ a b, (stack s).Contains a → (stack s).Contains b → p.physical a = p.physical b → a = b

theorem patch_word_byte (s : Machine) (physical value : Address) (i : Nat) (within : i < 8) :
    (patchWord s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  let write := fun (m : Machine) (j : Nat) =>
    patchRAM m (physical + BitVec.ofNat 64 j) ((value >>> (8 * j)).setWidth 8)
  have indexed (n : Nat) (fit : n ≤ 8) (hit : i < n) :
      ((List.range n).foldl write s).mem[(physical + BitVec.ofNat 64 i).toNat]? =
        some ((value >>> (8 * i)).setWidth 8) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases same : i = n
      · subst i
        exact patchRAM_at _ _ _
      · change (patchRAM _ _ _).mem[_]? = _
        rw [patchRAM_outside]
        · exact ih (by omega) (by omega)
        · intro eq
          apply same
          have addressEq := BitVec.eq_of_toNat_eq eq
          have indexEq : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
            have cancel := congrArg (fun a : Address => a - physical) addressEq
            simpa [BitVec.add_comm physical] using cancel
          have naturals := congrArg BitVec.toNat indexEq
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] using naturals
  exact indexed 8 (by decide) within

private theorem distinct_slot_bytes {p : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked p s base stop)
    (distinct : DistinctSlots p s)
    {i j a b : Nat} (fitI : i < 13) (fitJ : j < 13) (fitA : a < 8) (fitB : b < 8) (apart : i ≠ j) :
    p.physical (slotAddress s i) + BitVec.ofNat 64 a ≠ p.physical (slotAddress s j) + BitVec.ofNat 64 b := by
  obtain ⟨spanI, alignedI⟩ := spill_slot entry i fitI
  obtain ⟨spanJ, alignedJ⟩ := spill_slot entry j fitJ
  rw [← entry.contiguous _ spanI alignedI a fitA,
    ← entry.contiguous _ spanJ alignedJ b fitB]
  intro eq
  have virtual := distinct _ _ (spanI a fitA) (spanJ b fitB) eq
  unfold slotAddress at virtual
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (stack s).base).mp virtual)
  have sums : 8 * i + a = 8 * j + b := by
    simpa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i + a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * j + b < 2 ^ 64 by omega)] using offsets
  omega

private theorem spill_byte {p : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked p s base stop)
    (distinct : DistinctSlots p s)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (pushState p s base n).mem[(p.physical (slotAddress s i) + BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (patchWord (put (pushState p s base n) .nextPC (slotPC base (n + 1)))
      (p.physical (slotAddress s n)) (snapshot s n)).mem[_]? = _
    by_cases atEnd : i = n
    · subst i
      exact patch_word_byte _ _ _ _ byte
    · rw [patch_word_outside (fun j jFits =>
        distinct_slot_bytes entry distinct (by omega) (by omega) byte jFits atEnd)]
      exact ih (by omega) (by omega)

theorem saved_after {p : Placement} {s t : Machine} {base : Address} (entry : SaveEntry linked p s base stop)
    (distinct : DistinctSlots p s)
    (same : ∀ i < 13, ∀ j < 8,
      t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 j)).toNat]? =
      (pushState p s base 13).mem[(p.physical (slotAddress s i + BitVec.ofNat 64 j)).toNat]?) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (slotAddress s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := spill_slot entry i fit
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (slotAddress s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [same i fit _ byteFits, entry.contiguous _ span aligned _ byteFits,
    spill_byte entry distinct 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

end Discv5.PacketEncode.RISCV64
