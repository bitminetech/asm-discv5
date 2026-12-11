import Proofs.Discv5NodeAddRISCV64Slot

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem qualifies_congr (a b : Discv5.NodeFind.Slot) (left right : Nat → BitVec 8)
    (marker : a.marker = b.marker)
    (bytes : ∀ j < 32, a.identifier j = b.identifier j ∧ left j = right j) :
    Discv5.NodeFind.qualifies left a = Discv5.NodeFind.qualifies right b := by
  unfold Discv5.NodeFind.qualifies
  rw [marker]
  congr 2
  unfold Discv5.Reference.byteEqual
  congr 1
  apply propext
  simp only [List.all_eq_true]
  constructor <;> intro h j hj
  · rw [← (bytes j (List.mem_range.mp hj)).1, ← (bytes j (List.mem_range.mp hj)).2]
    exact h j hj
  · rw [(bytes j (List.mem_range.mp hj)).1, (bytes j (List.mem_range.mp hj)).2]
    exact h j hj

theorem search_congr (a b : Nat → Discv5.NodeFind.Slot) (x y : Nat → BitVec 8)
    (start remaining : Nat) (agree : ∀ i, start ≤ i → i < start + remaining →
      Discv5.NodeFind.qualifies x (a i) = Discv5.NodeFind.qualifies y (b i)) :
    Discv5.NodeFind.search a x start remaining = Discv5.NodeFind.search b y start remaining := by
  induction remaining generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.NodeFind.search, agree start (by omega) (by omega)]
    split
    · rfl
    · apply ih
      intro i low high
      exact agree i (by omega) (by omega)

private theorem search_bound {a : Nat → Discv5.NodeFind.Slot} {needle : Nat → BitVec 8}
    {start remaining i : Nat} (found : Discv5.NodeFind.search a needle start remaining = some i) :
    i < start + remaining := by
  induction remaining generalizing start with
  | zero => simp [Discv5.NodeFind.search] at found
  | succ remaining ih =>
    unfold Discv5.NodeFind.search at found
    split at found
    · have equal := Option.some.inj found
      omega
    · have fit := ih found
      omega

def selectedSlot (p : Placement) (s : Machine) (enr : EthLib.Networking.Enr.Enr) : Option Nat :=
  Discv5.NodeFind.reference (fun i => ((tableView p s).slots i).findView) (idBytes (decodedRecord p s enr).id)

theorem selected_slot_bound {p : Placement} {s : Machine} {enr : EthLib.Networking.Enr.Enr}
    {i : Nat} (found : selectedSlot p s enr = some i) : i < 442 := search_bound found

theorem find_slot_address (p : Placement) (s : Machine) (i : Nat) :
    Discv5.NodeFind.RISCV64.slotAddress (tableBase p s) i = slotAddress (tableView p s) i := by
  change tableBase p s + BitVec.ofNat 64 (i * 448) = tableBase p s + BitVec.ofNat 64 (448 * i)
  rw [Nat.mul_comm i]

theorem find_index {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FindLoans p s t) :
    Discv5.NodeFind.reference (Discv5.NodeFind.RISCV64.slotData p t) (Discv5.NodeFind.RISCV64.request p t) =
      selectedSlot p s enr := by
  have tableEq : Discv5.NodeFind.RISCV64.table p t = tableBase p s := congrArg Region.base loans.table
  unfold selectedSlot Discv5.NodeFind.reference
  apply search_congr
  intro i _ fit
  have slotFit : i < 442 := fit
  apply qualifies_congr
  · change (view p t).byteAt (Discv5.NodeFind.RISCV64.slotAddress (Discv5.NodeFind.RISCV64.table p t) i + 104#64) =
      (view p s).byteAt (slotAddress (tableView p s) i + 104#64)
    rw [tableEq,find_slot_address]
    exact stackOnly.slotByte entry slotFit (j := 104) (by decide)
  · intro j wordFits
    have needle : Discv5.NodeFind.RISCV64.request p t j = idBytes (decodedRecord p s enr).id j := by
      unfold Discv5.NodeFind.RISCV64.request
      rw [loans.needle]
      change (view p t).byteAt (enrBase s + BitVec.ofNat 64 j) = idBytes (readNodeId (view p s) (enrBase s)) j
      rw [node_id_byte _ _ wordFits]
      exact stackOnly.enrByte entry (by omega)
    refine ⟨?_,needle⟩
    change (view p t).byteAt (Discv5.NodeFind.RISCV64.slotAddress (Discv5.NodeFind.RISCV64.table p t) i +
        0#64 + BitVec.ofNat 64 j) = idBytes (readNodeId (view p s) (slotAddress (tableView p s) i)) j
    rw [BitVec.add_zero,tableEq,find_slot_address,node_id_byte _ _ wordFits]
    exact stackOnly.slotByte entry slotFit (by omega)

theorem find_reference {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FindLoans p s t) :
    Discv5.NodeFind.RISCV64.resultAddress p t =
      ((selectedSlot p s enr).map (slotAddress (tableView p s))).getD 0 := by
  have tableEq : Discv5.NodeFind.RISCV64.table p t = tableBase p s := congrArg Region.base loans.table
  unfold Discv5.NodeFind.RISCV64.resultAddress
  rw [tableEq]
  rw [find_index entry stackOnly loans]
  rw [show Discv5.NodeFind.RISCV64.slotAddress (tableBase p s) = slotAddress (tableView p s) from funext (find_slot_address p s)]

theorem saved_after_nested_stack {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (stackBase : (Discv5.NodeFind.RISCV64.stack t).base = (stack s).base)
    (saved : SavedImage p s t)
    (outside : ∀ physical, ¬Discv5.NodeFind.RISCV64.OwnedPhysical p t physical →
      u.mem[physical.toNat]? = t.mem[physical.toNat]?) :
    SavedImage p s u := by
  intro i fit
  rw [← saved i fit]
  apply mappedBytes_congr_at
  intro j width
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply outside
  rintro ⟨a,onChild,aliases⟩
  let b := savedSlot s i + BitVec.ofNat 64 j
  have onRoot : (stack s).Contains b := (spill_slot entry i fit).1 j width
  have differs : a ≠ b := by
    intro eq
    subst a
    have hi := onChild.2
    change b.toNat < (Discv5.NodeFind.RISCV64.stack t).base.toNat + 112 at hi
    rw [stackBase,stack_nat entry] at hi
    have lo : (localStack s).base.toNat ≤ b.toNat := by
      have f : (localStack s).Contains b := by
        unfold b savedSlot
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in_region (local_stack_valid entry) (show 8 * i + j < 144 by omega)
      exact f.1
    rw [local_stack_nat entry] at lo
    have below := entry.stackBelow
    omega
  have root : (stack s).Contains a := by
    change (Discv5.NodeFind.RISCV64.stack t).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.NodeFind.RISCV64.stack t).base.toNat + 112 at onChild
    change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
    rw [stackBase] at onChild
    omega
  exact entry.platform.backingSeparate a b differs ⟨stack s,by simp [writeRegions],root⟩
    (.inl ⟨stack s,by simp [readRegions],onRoot⟩) aliases.symm

end Discv5.NodeAdd.RISCV64
