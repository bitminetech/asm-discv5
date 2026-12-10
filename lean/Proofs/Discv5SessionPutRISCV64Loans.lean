import Proofs.Discv5SessionPutRISCV64Execute
import Proofs.Discv5SessionPutReference

namespace Discv5.SessionPut.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SessionFind (slotSize slotCount sessionsOffset)
open Discv5.SessionFind.RISCV64 (slotAddress statePointer)

theorem span_offset {r : Region} {offset width : Nat}
    (valid : r.Valid) (inside : offset + width ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 offset) width := by
  intro i hi
  have fits : r.base.toNat + r.size ≤ 2^64 := valid
  have small : offset + i < 2^64 := by omega
  have addrSmall : r.base.toNat + (offset + i) < 2^64 := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt addrSmall]
  omega

theorem localStack_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (localStack s).base.toNat = (stackPointer s).toNat - 112 := by
  apply BitVec.toNat_sub_of_le
  have := entry.stackLower
  change 112 ≤ (stackPointer s).toNat
  omega

theorem stack_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 224 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem localStack_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (localStack s).Valid := by
  change (localStack s).base.toNat + 112 ≤ 2^64
  rw [localStack_nat entry]
  have bound := (stackPointer s).isLt
  omega

theorem stack_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 224 ≤ 2^64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  omega

theorem localStack_inside {p : Placement} {s : Machine} {base addr : Address} (entry : Entry p s base)
    (inside : (localStack s).Contains addr) : (stack s).Contains addr := by
  change (localStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (localStack s).base.toNat + 112 at inside
  change (stack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (stack s).base.toNat + 224
  rw [localStack_nat entry] at inside
  rw [stack_nat entry]
  have lower := entry.stackLower
  omega

theorem local_word {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fits : i < 14) :
    let addr := (localStack s).base + BitVec.ofNat 64 (8 * i)
    Span (localStack s) addr 8 ∧ addr.toNat % 8 = 0 := by
  have safe := localStack_valid entry
  refine ⟨span_offset safe (by change 8 * i + 8 ≤ 112; omega), ?_⟩
  change (localStack s).base.toNat + 112 ≤ 2^64 at safe
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
    localStack_nat entry]
  have align := entry.stackAligned
  have lower := entry.stackLower
  omega

theorem table_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (table p s).toNat = (statePointer p s).toNat + sessionsOffset := by
  have fit := entry.tableValid
  change (statePointer p s).toNat + 200112 + 28672 ≤ 18446744073709551616 at fit
  have bound : (statePointer p s).toNat + 200112 < 18446744073709551616 := by omega
  change (statePointer p s + 200112#64).toNat = (statePointer p s).toNat + 200112
  exact BitVec.toNat_add_of_lt bound

theorem table_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (tableLoan p s).Valid := by
  change (table p s).toNat + slotCount * slotSize ≤ 2^64
  rw [table_nat entry]
  exact entry.tableValid

theorem table_field {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i offset width : Nat} (listed : i < slotCount) (inside : offset + width ≤ slotSize) :
    Span (tableLoan p s) (slotAddress (table p s) i + BitVec.ofNat 64 offset) width := by
  have within : i * slotSize + offset + width ≤ slotCount * slotSize := by
    have le := Nat.mul_le_mul_right slotSize (show i + 1 ≤ slotCount by omega)
    rw [Nat.add_mul, Nat.one_mul] at le
    omega
  change Span (tableLoan p s)
    ((table p s + BitVec.ofNat 64 (i * slotSize)) + BitVec.ofNat 64 offset) width
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span_offset (table_valid entry) within

theorem slot_nat (address : Address) (i : Nat) (listed : i < 256)
    (fit : address.toNat + 28672 ≤ 18446744073709551616) :
    (slotAddress address i).toNat = address.toNat + i * 112 := by
  have small : i * 112 < 18446744073709551616 := by omega
  have offset : (BitVec.ofNat 64 (i * 112)).toNat = i * 112 :=
    Nat.mod_eq_of_lt small
  have bound : address.toNat + (BitVec.ofNat 64 (i * 112)).toNat < 2 ^ 64 := by
    rw [offset]
    omega
  change (address + BitVec.ofNat 64 (i * 112)).toNat = _
  exact (BitVec.toNat_add_of_lt bound).trans (congrArg (address.toNat + ·) offset)

private theorem selected_offset {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ i < 256, (SelectedAddress p s).toNat = (table p s).toNat + i * 112 := by
  have fit := table_valid entry
  change (table p s).toNat + 28672 ≤ 18446744073709551616 at fit
  let i := selected (Discv5.SessionFind.RISCV64.slotData p s)
    (Discv5.SessionFind.RISCV64.request p s) (Discv5.SessionFind.RISCV64.endpointBytes p s)
  have listed : i < 256 := selected_bound _ _ _
  exact ⟨i, listed, slot_nat _ _ listed fit⟩

theorem selected_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (SelectedAddress p s).toNat + slotSize ≤ (table p s).toNat + slotCount * slotSize := by
  obtain ⟨i, listed, offset⟩ := selected_offset entry
  change (SelectedAddress p s).toNat + 112 ≤ (table p s).toNat + 28672
  omega

theorem output_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (outputSlot p s).Valid := by
  exact Nat.le_trans (selected_nat entry) (table_valid entry)


theorem output_inside {p : Placement} {s : Machine} {base addr : Address} (entry : Entry p s base)
    (inside : (outputSlot p s).Contains addr) : (tableLoan p s).Contains addr := by
  have upper := selected_nat entry
  obtain ⟨i, _, offset⟩ := selected_offset entry
  change (SelectedAddress p s).toNat ≤ addr.toNat ∧ addr.toNat < (SelectedAddress p s).toNat + slotSize at inside
  change (table p s).toNat ≤ addr.toNat ∧ addr.toNat < (table p s).toNat + slotCount * slotSize
  omega

theorem inputData_readable {p : Placement} {s : Machine} {addr : Address}
    (data : Discv5.SessionFind.RISCV64.InputData p s addr) : Readable p s addr := by
  rcases data with ctx | tab | id | ep
  · exact .inl (.inl ctx)
  · exact .inr (.inl tab)
  · exact .inl (.inr (.inr (.inl id)))
  · exact .inl (.inr (.inr (.inr (.inl ep))))

theorem stack_physical_apart {p : Placement} {s : Machine} {base a b : Address} (entry : Entry p s base)
    (protectedAddr : InputCode base a ∨ Discv5.SessionFind.RISCV64.InputData p s a)
    (stackAddr : (stack s).Contains b) : p.physical a ≠ p.physical b := by
  rcases protectedAddr with code | ctx | tab | id | ep
  · exact entry.platform.immutable _ _ (.inl code) (.inr stackAddr)
  · exact entry.platform.immutable _ _ (.inr (.inl ctx)) (.inr stackAddr)
  · by_cases chosen : (outputSlot p s).Contains a
    · intro alias
      have eq := entry.platform.distinct _ _ (.inl chosen) (.inr stackAddr) alias
      exact (entry.stackApart _ stackAddr).2.1 (.inr (.inl (eq ▸ tab)))
    · exact entry.platform.immutable _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨tab, chosen⟩)))))))
        (.inr stackAddr)
  · exact entry.platform.immutable _ _ (.inr (.inr (.inr (.inl id)))) (.inr stackAddr)
  · exact entry.platform.immutable _ _ (.inr (.inr (.inr (.inr (.inl ep))))) (.inr stackAddr)

end Discv5.SessionPut.RISCV64
