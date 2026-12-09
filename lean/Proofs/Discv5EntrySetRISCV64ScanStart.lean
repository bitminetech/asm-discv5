import Proofs.Discv5EntrySetRISCV64Start
import Proofs.Discv5EntrySetRISCV64Data

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem table_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (table s).Valid := by
  change (countAddress s).toNat + (8 + capacity * slotSize) ≤ 2^64
  have bound := entry.stateValid
  simp only [countAddress, countOffset, entriesOffset, capacity, slotSize, BitVec.toNat_add,
    BitVec.toNat_ofNat] at bound ⊢
  simp only [show 496 % 2^64 = 496 by decide]
  rw [Nat.mod_eq_of_lt (show (stateAddress s).toNat + 496 < 2^64 by omega)]
  omega

theorem count_inside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (fit : i < 8) : (table s).Contains (countAddress s + BitVec.ofNat 64 i) := by
  exact offset_in_region (table_valid entry) (by simp [table, capacity, slotSize]; omega)

theorem count_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (countAddress s).toNat % 8 = 0 := by
  have bound := entry.stateValid
  have aligned := entry.stateAligned
  simp only [countAddress, countOffset, entriesOffset, capacity, slotSize,
    BitVec.toNat_add, BitVec.toNat_ofNat] at bound ⊢
  simp only [show 496 % 2^64 = 496 by decide]
  rw [Nat.mod_eq_of_lt (show (stateAddress s).toNat + 496 < 2^64 by omega)]
  omega

private theorem mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem scan_start {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x23 = some (mappedBytes (view p s) (countAddress s) 8) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨trace, u, start, c, r9, r18, r19, r20, r21, memory, preserved⟩ := setup_arguments entry
  have span (i : Nat) (fit : i < 8) : Readable s (countAddress s + BitVec.ofNat 64 i) :=
    ⟨table s, by simp [readRegions], count_inside entry i fit⟩
  have aligned : (stateAddress s + (496 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [countAddress,countOffset] using count_aligned entry
  have val : mappedBytes (view p u) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
    apply mappedBytes_congr_at
    intro i fit
    apply preserved _ (span i fit)
    intro inStack
    exact entry.stackApart (table s) (by simp) _ inStack (count_inside entry i fit)
  obtain ⟨a, ca⟩ := c.loadAt (j := (20 : SiteIndex)) entry .x9 .x23 (stateAddress s) 496
    (by simpa [prepared,Gpr.read,read_put_other] using r9)
    (by simpa [countAddress,countOffset] using span) aligned rfl rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (21 : SiteIndex)) entry .x22 .zero 0 0 rfl rfl rfl
  refine ⟨_,_,(start.append a).append b,cb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,val,countAddress,countOffset,r9,r18,r19,r20,r21]
  all_goals try simpa [countAddress,countOffset] using val
  all_goals try exact memory
  intro addr readable away
  exact preserved addr readable away

end Discv5.EntrySet.RISCV64
