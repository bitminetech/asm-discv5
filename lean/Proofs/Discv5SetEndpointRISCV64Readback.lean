import Proofs.Discv5SetEndpointRISCV64Spills
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mapped_octet (m : LinuxMapping) (p : Address) (byte : Nat) (within : byte < 8) :
    (mappedBytes m p 8).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p 8 byte i within hi]
  simp [hi]

private theorem patch_word_byte (s : Machine) (physical value : Address) (i : Nat) (within : i < 8) :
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

private theorem distinct_slot_bytes {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j a b : Nat} (fitI : i < 13) (fitJ : j < 13) (fitA : a < 8) (fitB : b < 8) (apart : i ≠ j) :
    p.physical (spillSlot s i) + BitVec.ofNat 64 a ≠ p.physical (spillSlot s j) + BitVec.ofNat 64 b := by
  obtain ⟨spanI, alignedI⟩ := spill_slot entry i fitI
  obtain ⟨spanJ, alignedJ⟩ := spill_slot entry j fitJ
  have ownI : ∀ k < 8, Writable s (spillSlot s i + BitVec.ofNat 64 k) :=
    fun k hk => ⟨stack s, by simp [writeRegions], spanI k hk⟩
  have ownJ : ∀ k < 8, Writable s (spillSlot s j + BitVec.ofNat 64 k) :=
    fun k hk => ⟨stack s, by simp [writeRegions], spanJ k hk⟩
  rw [← entry.platform.contiguous _ ownI alignedI a fitA,
    ← entry.platform.contiguous _ ownJ alignedJ b fitB]
  intro eq
  have virtual : spillSlot s i + BitVec.ofNat 64 a = spillSlot s j + BitVec.ofNat 64 b := by
    by_cases same : spillSlot s i + BitVec.ofNat 64 a = spillSlot s j + BitVec.ofNat 64 b
    · exact same
    · exact False.elim (entry.platform.backingSeparate _ _ same (ownI a fitA) (.inr (ownJ b fitB)) eq)
  unfold spillSlot at virtual
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (localStack s).base).mp virtual)
  have sums : 8 * i + a = 8 * j + b := by
    simpa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i + a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * j + b < 2 ^ 64 by omega)] using offsets
  omega

private theorem spill_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory p s n).mem[(p.physical (spillSlot s i) + BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spillMemory
    by_cases atEnd : i = n
    · subst i
      exact patch_word_byte _ _ _ _ byte
    · rw [patch_word_outside (fun j jFits =>
        distinct_slot_bytes entry (by omega) (by omega) byte jFits atEnd)]
      exact ih (by omega) (by omega)

theorem saved_word {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (same : t.mem = (spillMemory p s 13).mem) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (spillSlot s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := spill_slot entry i fit
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (spillSlot s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (spillSlot s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  have own : ∀ k < 8, Writable s (spillSlot s i + BitVec.ofNat 64 k) :=
    fun k hk => ⟨stack s, by simp [writeRegions], span k hk⟩
  rw [same, entry.platform.contiguous _ own aligned _ byteFits,
    spill_byte entry 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

def SpillIntact (p : Placement) (s t : Machine) : Prop :=
  ∀ i < 13, ∀ j < 8,
    (view p t).byteAt (spillSlot s i + BitVec.ofNat 64 j) =
      (view p (spillMemory p s 13)).byteAt (spillSlot s i + BitVec.ofNat 64 j)

theorem saved_word_intact {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (intact : SpillIntact p s t) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (spillSlot s i) 8 = snapshot s i := by
  rw [← saved_word entry rfl i fit]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have splitBit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have current := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (spillSlot s i) (bit / 8) byteFits)
  have original := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p (spillMemory p s 13)) (spillSlot s i) (bit / 8) byteFits)
  simp only [BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and, splitBit] at current original
  rw [current, original, intact i fit (bit / 8) byteFits]

end Discv5.SetEndpoint.RISCV64
