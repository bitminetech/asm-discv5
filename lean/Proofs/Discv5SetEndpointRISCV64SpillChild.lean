import Proofs.Discv5SetEndpointRISCV64Readback
import Proofs.Discv5SetEndpointRISCV64ChildBoundary
import Equal.Discv5EntrySetRISCV64

namespace Discv5.SetEndpoint.RISCV64
set_option maxRecDepth 4096
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem spill_local {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i j : Nat) (fi : i < 13) (fj : j < 8) :
    (localStack s).Contains (spillSlot s i + BitVec.ofNat 64 j) := by
  have valid := local_stack_valid entry
  change (localStack s).base.toNat + 128 ≤ 2^64 at valid
  change (localStack s).Contains ((localStack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show (localStack s).base.toNat + (8 * i + j) < 2^64 by omega)]
  change (localStack s).base.toNat ≤ (localStack s).base.toNat + (8 * i + j) ∧
    (localStack s).base.toNat + (8 * i + j) < (localStack s).base.toNat + 128
  omega

theorem spill_intact_memory {p : Placement} {s u t : Machine}
    (intact : SpillIntact p s u) (memory : t.mem = u.mem) : SpillIntact p s t := by
  intro i fi j fj
  change (t.mem[(p.physical (spillSlot s i + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [memory]
  exact intact i fi j fj

theorem spill_initial {p : Placement} {s u : Machine}
    (memory : u.mem = (spillMemory p s 13).mem) : SpillIntact p s u := by
  intro i fi j fj
  change (u.mem[(p.physical (spillSlot s i + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [memory]
  rfl

theorem child_spill_preserved {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p s base)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace)
    (intact : SpillIntact p s u) : SpillIntact p s t := by
  intro i fi j fj
  let addr := spillSlot s i + BitVec.ofNat 64 j
  have inLocal :=  spill_local entry i j fi fj
  have inStack : (stack s).Contains addr := local_stack_inside entry inLocal
  have own : Writable s addr := ⟨stack s, by simp [writeRegions], inStack⟩
  have outside : ¬Discv5.EntrySet.RISCV64.OwnsWrite p u (p.physical addr) := by
    rintro ⟨a,write,eq⟩
    have parentWrite : Writable s a := child_write_inside sp state write
    obtain ⟨r,member,inside⟩ := write
    simp only [Discv5.EntrySet.RISCV64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    have apart : a ≠ addr := by
      intro same
      subst a
      rcases member with rfl | rfl
      · change (Discv5.EntrySet.RISCV64.stack u).base.toNat ≤ addr.toNat ∧
          addr.toNat < (Discv5.EntrySet.RISCV64.stack u).base.toNat + 112 at inside
        change (localStack s).base.toNat ≤ addr.toNat ∧
          addr.toNat < (localStack s).base.toNat + 128 at inLocal
        rw [child_stack_base sp,stack_nat entry] at inside
        rw [local_stack_nat entry] at inLocal
        have low := entry.stackBelow
        omega
      · have noOverlap := entry.stackApart (table s) (by simp)
        exact noOverlap addr inStack (by simpa [child_table_eq state] using inside)
    exact entry.platform.backingSeparate _ _ apart parentWrite (.inr own) eq
  have memory := (_root_.RISCV64.discv5_entry_set.equal.memorySafety p u (entrySetPC base) t trace ready done).2.2 _ outside
  change (t.mem[(p.physical addr).toNat]?).getD 0 = _
  rw [memory]
  exact intact i fi j fj

end Discv5.SetEndpoint.RISCV64
