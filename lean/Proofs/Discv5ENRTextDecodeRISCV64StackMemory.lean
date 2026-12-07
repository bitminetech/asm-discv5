import Proofs.Discv5ENRTextDecodeRISCV64Restore
import Proofs.Discv5ENRTextDecodeRISCV64Data

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside slotAddress snapshot spillMemory push_mem)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet)

/-- The ABI's 13 private, aligned stack slots have separate physical bytes
and the address translation is contiguous within each eight-byte slot. -/
structure StackMapping (p : Placement) (s : Machine) : Prop where
  contiguous : ∀ i < 13, ∀ j < 8,
    p.physical (slotAddress s i + BitVec.ofNat 64 j) =
      p.physical (slotAddress s i) + BitVec.ofNat 64 j
  distinct : ∀ i < 13, ∀ k < 13, i ≠ k → ∀ j < 8, ∀ l < 8,
    p.physical (slotAddress s i) + BitVec.ofNat 64 j ≠
      p.physical (slotAddress s k) + BitVec.ofNat 64 l

private theorem write_word_byte (s : Machine) (physical value : Address) (i : Nat) (within : i < 8) :
    (patchWord s physical value).mem[(physical+BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  let write := fun (m : Machine) (j : Nat) =>
    patchRAM m (physical+BitVec.ofNat 64 j) ((value >>> (8 * j)).setWidth 8)
  have indexed (n : Nat) (fit : n ≤ 8) (hit : i < n) :
      ((List.range n).foldl write s).mem[(physical+BitVec.ofNat 64 i).toNat]? =
        some ((value >>> (8 * i)).setWidth 8) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      by_cases same : i = n
      · subst i
        exact patchRAM_at _ _ _
      · change (patchRAM _ _ _).mem[_]? = _
        rw [patchRAM_outside]
        · exact ih (by omega) (by omega)
        · intro eq
          apply same
          have addrEq := BitVec.eq_of_toNat_eq eq
          have indexEq := (BitVec.add_right_inj physical).mp addrEq
          have naturals := congrArg BitVec.toNat indexEq
          simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
            Nat.mod_eq_of_lt (show n < 2^64 by omega)] using naturals
  exact indexed 8 (by decide) within

private def privatePlacement (p : Placement) : Discv5.Bucket.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.readable,p.writable,p.ordinary⟩

private theorem spill_byte {p : Placement} {s : Machine} (mapping : StackMapping p s)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory (privatePlacement p) s n).mem[(p.physical (slotAddress s i)+BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spillMemory
    by_cases atEnd : i = n
    · subst i
      exact write_word_byte _ _ _ _ byte
    · change (patchWord (spillMemory (privatePlacement p) s n) (p.physical (slotAddress s n))
          (snapshot s n)).mem[(p.physical (slotAddress s i)+BitVec.ofNat 64 a).toNat]? = _
      rw [patch_word_outside (fun j jFits =>
        mapping.distinct i (by omega) n (by omega) atEnd a byte j jFits)]
      exact ih (by omega) (by omega)

def StackIntact (p : Placement) (s t : Machine) (base : Address) : Prop :=
  ∀ i < 13, ∀ j < 8,
    let a := p.physical (slotAddress s i) + BitVec.ofNat 64 j
    t.mem[a.toNat]? = (spilled p s base 13).mem[a.toNat]?

theorem saved_word {p : Placement} {s t : Machine} {base : Address}
    (mapping : StackMapping p s) (intact : StackIntact p s t base) (i : Nat) (fit : i < 13) :
    mappedBytes (codeView p t) (slotAddress s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (codeView p t) (slotAddress s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside,decide_true,Bool.true_and,bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 (bit/8))).toNat]?).getD 0).getLsbD _ = _
  rw [mapping.contiguous i fit (bit/8) byteFits,intact i fit (bit/8) byteFits]
  have spills : (spilled p s base 13).mem = (spillMemory (privatePlacement p) s 13).mem :=
    push_mem _ _ _ _
  rw [spills,spill_byte mapping 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight,inside,bitSplit]

end Discv5.ENRTextDecode.RISCV64
