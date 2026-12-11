import Proofs.Discv5NodeAddRISCV64Prologue
import Proofs.Discv5IPLANRISCV64Paths
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private theorem word_mem (s t : Machine) (addr value : Address) (same : s.mem = t.mem) :
    (patchWord s addr value).mem = (patchWord t addr value).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih _ _
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

theorem push_mem (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).mem = (spillMemory place s n).mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (patchWord (put (pushState place s base n) .nextPC _) _ _).mem =
      (patchWord (spillMemory place s n) _ _).mem
    exact word_mem _ _ _ _ ih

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

private theorem distinct_slot_bytes {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {i j a b : Nat} (fitI : i < 13) (fitJ : j < 13) (fitA : a < 8) (fitB : b < 8) (apart : i ≠ j) :
    p.physical (savedSlot s i) + BitVec.ofNat 64 a ≠ p.physical (savedSlot s j) + BitVec.ofNat 64 b := by
  obtain ⟨spanI, alignedI⟩ := spill_slot entry i fitI
  obtain ⟨spanJ, alignedJ⟩ := spill_slot entry j fitJ
  have ownsI (k : Nat) (hk : k < 8) : Writable p s (savedSlot s i + BitVec.ofNat 64 k) :=
    ⟨stack s, by simp [writeRegions], spanI k hk⟩
  have ownsJ (k : Nat) (hk : k < 8) : Writable p s (savedSlot s j + BitVec.ofNat 64 k) :=
    ⟨stack s, by simp [writeRegions], spanJ k hk⟩
  rw [← entry.platform.writeContiguous _ 8 (.inr rfl) ownsI alignedI a fitA,
    ← entry.platform.writeContiguous _ 8 (.inr rfl) ownsJ alignedJ b fitB]
  apply entry.platform.backingSeparate _ _ ?_ (ownsI a fitA) (.inr (ownsJ b fitB))
  intro virtual
  unfold savedSlot at virtual
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (localStack s).base).mp virtual)
  have sums : 8 * i + a = 8 * j + b := by
    simpa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i + a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * j + b < 2 ^ 64 by omega)] using offsets
  omega

private theorem spill_byte {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory p s n).mem[(p.physical (savedSlot s i) + BitVec.ofNat 64 a).toNat]? =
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

theorem saved_word {p : Placement} {s t : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (same : t.mem = (spillMemory p s 13).mem) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (savedSlot s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := spill_slot entry i fit
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (savedSlot s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (savedSlot s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  have owns (j : Nat) (hj : j < 8) : Writable p s (savedSlot s i + BitVec.ofNat 64 j) :=
    ⟨stack s, by simp [writeRegions], span j hj⟩
  rw [same, entry.platform.writeContiguous _ 8 (.inr rfl) owns aligned _ byteFits,
    spill_byte entry 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

def OwnsStack (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ address, (stack s).Contains address ∧ p.physical address = physical

theorem spill_outside_stack {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (n : Nat) (fit : n ≤ 13)
    (physical : Address) (outside : ¬OwnsStack p s physical) :
    (spillMemory p s n).mem[physical.toNat]? = s.mem[physical.toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    have owns (j : Nat) (hj : j < 8) : Writable p s (savedSlot s n + BitVec.ofNat 64 j) :=
      ⟨stack s, by simp [writeRegions], span j hj⟩
    have separated (j : Nat) (hj : j < 8) : physical ≠ p.physical (savedSlot s n) + BitVec.ofNat 64 j := by
      rw [← entry.platform.writeContiguous _ 8 (.inr rfl) owns aligned j hj]
      intro alias
      exact outside ⟨_, span j hj, alias.symm⟩
    exact (patch_word_outside separated).trans (ih (by omega))

end Discv5.NodeAdd.RISCV64
