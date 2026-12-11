import Proofs.Discv5NodeAddRISCV64Payload

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def WritesWithin (p : Placement) (s t : Machine) (address : Address) (length : Nat) : Prop :=
  ∀ physical : Nat, (∀ j < length, physical ≠ (p.physical (address + BitVec.ofNat 64 j)).toNat) →
    t.mem[physical]? = s.mem[physical]?

theorem WritesWithin.trans {p : Placement} {s t u : Machine} {addr : Address} {length : Nat}
    (first : WritesWithin p s t addr length) (second : WritesWithin p t u addr length) :
    WritesWithin p s u addr length :=
  fun physical denied => (second physical denied).trans (first physical denied)

theorem WritesWithin.widen {p : Placement} {s t : Machine} {addr : Address} {off len size : Nat}
    (footprint : WritesWithin p s t (addr + BitVec.ofNat 64 off) len) (fit : off + len ≤ size) :
    WritesWithin p s t addr size := by
  intro physical denied
  apply footprint
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact denied _ (by omega)

theorem WritesWithin.preserveByte {p : Placement} {s t u : Machine} {base addr a : Address}
    {length : Nat} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (footprint : WritesWithin p t u addr length)
    (grant : SpanOf (Writable p s) addr length) (read : Readable p s a ∨ Writable p s a)
    (outside : ∀ j < length, addr + BitVec.ofNat 64 j ≠ a) :
    (view p u).byteAt a = (view p t).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply footprint
  intro j hj alias
  exact entry.platform.backingSeparate _ _ (outside j hj) (grant j hj) read
    (BitVec.eq_of_toNat_eq alias).symm

private theorem patch_word_outside_nat (s : Machine) (base value : Address) (physical : Nat)
    (outside : ∀ j < 8, physical ≠ (base + BitVec.ofNat 64 j).toNat) :
    (Discv5.Bucket.RISCV64.patchWord s base value).mem[physical]? = s.mem[physical]? := by
  unfold Discv5.Bucket.RISCV64.patchWord
  have remaining : ∀ indices : List Nat, (∀ j ∈ indices, j < 8) → ∀ t : Machine,
      ((indices.foldl (fun u j => patchRAM u (base + BitVec.ofNat 64 j)
        ((value >>> (8*j)).setWidth 8)) t).mem[physical]?) = t.mem[physical]? := by
    intro indices
    induction indices with
    | nil => intro _ _; rfl
    | cons first rest ih =>
      intro bound t
      rw [List.foldl_cons,ih (fun j hj => bound j (List.mem_cons_of_mem first hj))]
      change (t.mem.insert (base + BitVec.ofNat 64 first).toNat _)[physical]? = _
      rw [Std.ExtHashMap.getElem?_insert]
      simp only [beq_iff_eq]
      rw [if_neg (Ne.symm (outside first (bound first (List.mem_cons_self ..))))]
  exact remaining _ (fun j hj => List.mem_range.mp hj) s

theorem stored_word_effect {p : Placement} {s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (site : SiteIndex) (value : Address)
    (grant : SpanOf (Writable p s) address 8) (aligned : address.toNat % 8 = 0) :
    WritesWithin p t (storedWord p base site t address value) address 8 ∧
    ∀ j < 8, (view p (storedWord p base site t address value)).byteAt
      (address + BitVec.ofNat 64 j) = (value >>> (8 * j)).setWidth 8 := by
  have contiguous := entry.platform.writeContiguous address 8 (.inr rfl) grant aligned
  constructor
  · intro physical outside
    change (Discv5.Bucket.RISCV64.patchWord (put t .nextPC _) (p.physical address) value).mem[physical]? =
      (put t .nextPC (fallPC base site)).mem[physical]?
    apply patch_word_outside_nat
    intro j hj
    rw [← contiguous j hj]
    exact outside j hj
  · intro j hj
    change ((Discv5.Bucket.RISCV64.patchWord (put t .nextPC _) (p.physical address) value).mem[
      (p.physical (address + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
    rw [contiguous j hj,patch_word_byte _ _ _ _ hj]
    rfl

def BytePatch (p : Placement) (s t : Machine) (address : Address) (length : Nat)
    (bytes : Nat → BitVec 8) : Prop :=
  WritesWithin p s t address length ∧
    ∀ j < length, (view p t).byteAt (address + BitVec.ofNat 64 j) = bytes j

theorem stored_byte_effect (p : Placement) (t : Machine) (base : Address)
    (site : SiteIndex) (address value : Address) :
    BytePatch p t (storedByte p base site t address value) address 1 (fun _ => value.setWidth 8) := by
  constructor
  · intro physical outside
    have unequal := outside 0 (by decide)
    rw [show address + BitVec.ofNat 64 0 = address by rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]] at unequal
    exact patchRAM_outside _ _ _ _ unequal
  · intro j hj
    have zero : j = 0 := by omega
    subst j
    rw [show address + BitVec.ofNat 64 0 = address by rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]]
    change ((patchRAM (put t .nextPC _) (p.physical address) (value.setWidth 8)).mem[(p.physical address).toNat]?).getD 0 = _
    rw [patchRAM_at]
    rfl

theorem BytePatch.word {p : Placement} {s t : Machine} {a val : Address}
    (effect : BytePatch p s t a 8 (fun j => (val >>> (8*j)).setWidth 8)) :
    mappedBytes (view p t) a 8 = val := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p t) a (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside,decide_true,Bool.true_and,bitSplit] at octet
  rw [octet,effect.2 _ byteFits]
  simp [BitVec.getLsbD_ushiftRight,inside,bitSplit]

theorem BytePatch.slotRead {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {i off length j : Nat} {bytes : Nat → BitVec 8}
    (entry : Entry p s base enr) (row : i < 442) (within : off + length ≤ 448) (index : j < 448)
    (patch : BytePatch p t u (slotAddress (tableView p s) i + BitVec.ofNat 64 off) length bytes) :
    (view p u).byteAt (slotAddress (tableView p s) i + BitVec.ofNat 64 j) =
      if off ≤ j ∧ j < off + length then bytes (j - off)
      else (view p t).byteAt (slotAddress (tableView p s) i + BitVec.ofNat 64 j) := by
  obtain ⟨valid,_,_,_⟩ := slot_region entry row
  have span (k : Nat) (hk : k < length) :
      Writable p s ((slotAddress (tableView p s) i + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_write_byte entry row (off+k) (by omega)
  have same (k : Nat) (hk : k < length) :
      (slotAddress (tableView p s) i + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
        slotAddress (tableView p s) i + BitVec.ofNat 64 j ↔ off + k = j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    constructor
    · intro alias
      have hn := congrArg BitVec.toNat alias
      change (slotAddress (tableView p s) i).toNat + 448 ≤ 2^64 at valid
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off + k < 2^64 by omega),
        Nat.mod_eq_of_lt (show j < 2^64 by omega),
        Nat.mod_eq_of_lt (show (slotAddress (tableView p s) i).toNat + (off+k) < 2^64 by omega),
        Nat.mod_eq_of_lt (show (slotAddress (tableView p s) i).toNat + j < 2^64 by omega)] at hn
      omega
    · intro h
      rw [h]
  split
  · rename_i hit
    have inside : j - off < length := by omega
    rw [← (same (j-off) inside).mpr (by omega)]
    exact patch.2 _ inside
  · rename_i miss
    exact patch.1.preserveByte entry span (.inr (slot_write_byte entry row j index))
      (fun k hk equal => miss (by have h := (same k hk).mp equal; omega))

end Discv5.NodeAdd.RISCV64
