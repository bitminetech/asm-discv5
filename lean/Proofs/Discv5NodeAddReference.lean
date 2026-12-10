import Reference.Discv5NodeAdd
import Proofs.Discv5NodeCount

namespace Discv5.NodeAdd
open Discv5.Reference.NodeCount (slots slotSize count prefix_free prefix_oldest OldestSpec scanSlots)

theorem search_in_range (table : Nat → Discv5.NodeFind.Slot) (needle : Nat → BitVec 8)
    (start budget : Nat) {i : Nat} (found : Discv5.NodeFind.search table needle start budget = some i) :
    start ≤ i ∧ i < start+budget := by
  induction budget generalizing start with
  | zero => simp [Discv5.NodeFind.search] at found
  | succ budget ih =>
    unfold Discv5.NodeFind.search at found
    split at found
    · have isHead := Option.some.inj found
      omega
    · obtain ⟨lo,hi⟩ := ih (start+1) found
      omega

theorem find_in_range {table : Table} {record : CheckedRecord} {i : Nat}
    (found : Discv5.NodeFind.reference (fun j => (table.slots j).findView) (idBytes record.id) = some i) :
    i < slots := by
  have bound := (search_in_range _ _ 0 Discv5.NodeFind.slotCount found).2
  exact bound

theorem free_index {table : Table} {bucket kind : Word} {i : Nat}
    (free : (count (fun j => (table.slots j).countView) bucket kind).free = some i) :
    i<slots ∧ (table.slots i).marker=0#8 := by
  let f := fun j => (table.slots j).countView
  have eq : (scanSlots f bucket kind slots).free = some i := free
  rw [prefix_free] at eq
  have marker := List.find?_some eq
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some eq),beq_iff_eq.mp marker⟩

theorem oldest_index {table : Table} {bucket kind : Word} {i : Nat}
    (old : (count (fun j => (table.slots j).countView) bucket kind).oldest = some i) :
    i<slots ∧ Discv5.Reference.NodeCount.qualifies bucket kind (table.slots i).countView = true := by
  let f := fun j => (table.slots j).countView
  have eq : (scanSlots f bucket kind slots).oldest = some i := old
  have contract := prefix_oldest f bucket kind slots
  rw [eq] at contract
  exact ⟨contract.1,contract.2.1⟩

theorem selected_in_range {table : Table} {bucket : Word} {ep : Discv5.ENREndpoint.Endpoint}
    {i : Nat} {marker b : BitVec 8} (selected : selectFree table bucket ep = .install i marker b ep) :
    i < slots := by
  unfold selectFree at selected
  dsimp only at selected
  split at selected
  · split at selected
    · contradiction
    · rename_i index selectedFree
      have eq : index = i := (Decision.install.inj selected).1
      subst index
      exact (free_index selectedFree).1
  · split at selected
    · contradiction
    · rename_i index selectedSome
      have eq : index = i := (Decision.install.inj selected).1
      subst index
      split at selectedSome
      · exact (free_index selectedSome).1
      · exact (oldest_index selectedSome).1

end Discv5.NodeAdd
