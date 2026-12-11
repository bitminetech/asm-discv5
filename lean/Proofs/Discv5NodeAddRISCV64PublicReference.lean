import Models.Discv5NodeAddRISCV64Contract
import Proofs.Discv5NodeAddRISCV64FindReference
import Proofs.Discv5NodeAddReference
import Proofs.Discv5NodeAddEthLib
import Proofs.Discv5NodeCountRISCV64Trace

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem public_find_agrees {p q : Placement} {a b : Machine}
    {left right : EthLib.Networking.Enr.Enr} (same : PublicEq p q a b left right) :
    selectedSlot p a left = selectedSlot q b right := by
  unfold selectedSlot Discv5.NodeFind.reference
  rw [same.nodeId]
  apply search_congr
  intro i _ upper
  have fields := same.slots i upper
  unfold Slot.findView Discv5.NodeFind.qualifies
  dsimp only
  by_cases free : ((tableView p a).slots i).marker = 0#8
  · simp [free,fields.marker.symm]
  · rw [fields.marker,fields.identifier free]

theorem public_count_agrees {p q : Placement} {a b : Machine}
    {left right : EthLib.Networking.Enr.Enr} (same : PublicEq p q a b left right)
    (bucket kind : Address) :
    Discv5.Reference.NodeCount.count (fun i => ((tableView p a).slots i).countView) bucket kind =
      Discv5.Reference.NodeCount.count (fun i => ((tableView q b).slots i).countView) bucket kind := by
  unfold Discv5.Reference.NodeCount.count
  apply Discv5.Model.NodeCount.RISCV64.scanSlots_congr
  intro i inside
  have fields := same.slots i inside
  simp [Slot.countView,fields.marker,fields.bucket,fields.added]

theorem public_slot_address {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) (i : Nat) :
    slotAddress (tableView p a) i = slotAddress (tableView q b) i := by
  simp only [slotAddress,tableView,same.tableAddress]

theorem public_ip_slots_agree {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) : ipSlots (tableView p a) = ipSlots (tableView q b) := by
  unfold ipSlots
  apply List.map_congr_left
  intro i member
  have fields := same.slots i (List.mem_range.mp member)
  simp only [public_slot_address same,fields.marker,fields.bucket,fields.endpoint]

theorem public_fits_agrees {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) (ep : Discv5.ENREndpoint.Endpoint) (bucket excluded : Address) :
    fits (tableView p a) ep bucket excluded = fits (tableView q b) ep bucket excluded := by
  unfold fits
  rw [same.policy,public_ip_slots_agree same]

theorem public_endpoint_agrees {p q : Placement} {a b : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} (entryA : Entry p a base left)
    (entryB : Entry q b base right) (same : PublicEq p q a b left right) :
    Discv5.ENREndpoint.reference (endpointFields p a) = Discv5.ENREndpoint.reference (endpointFields q b) := by
  obtain ⟨_,_,_,_,layoutA⟩ := entryA.endpointFields
  obtain ⟨_,_,_,_,layoutB⟩ := entryB.endpointFields
  exact Except.ok.inj ((udp_projection_eq layoutA).symm.trans (same.endpointProjection.trans (udp_projection_eq layoutB)))

theorem public_select_agrees {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) (bucket : Address) (ep : Discv5.ENREndpoint.Endpoint) :
    selectFree (tableView p a) bucket ep = selectFree (tableView q b) bucket ep := by
  unfold selectFree
  rw [public_count_agrees same bucket 1,public_count_agrees same bucket 2]

theorem public_reference_agrees {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) :
    reference (tableView p a) (decodedRecord p a left) = reference (tableView q b) (decodedRecord q b right) := by
  have proj := same.endpointProjection
  unfold reference
  change (match udpProjection left with | .error _ => Decision.omit | .ok (_, _) => _) =
    (match udpProjection right with | .error _ => Decision.omit | .ok (_, _) => _)
  rw [proj]
  cases projection : udpProjection right with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨accepted,ep⟩
    simp only
    rw [same.localId,same.nodeId]
    by_cases invalid : accepted = 0 ∨ (tableView q b).localId = (decodedRecord q b right).id
    · simp only [invalid,if_true]
    · simp only [invalid,if_false]
      have find := public_find_agrees same
      unfold selectedSlot at find
      rw [same.nodeId] at find
      rw [find]
      cases searched : selectedSlot q b right with
      | none =>
        unfold selectedSlot at searched
        rw [searched]
        rw [public_fits_agrees same,public_select_agrees same]
      | some i =>
        have inside := selected_slot_bound searched
        have fields := same.slots i inside
        unfold selectedSlot at searched
        rw [searched]
        change (if _ && fits (tableView p a) ep _ _ then _ else _) =
          (if _ && fits (tableView q b) ep _ _ then _ else _)
        simp only [decodedRecord]
        simp only [fields.sequence,congrArg UInt64.toNat same.sequence,fields.bucket,public_slot_address same,public_fits_agrees same]
        rfl

theorem public_pointer_agrees {p q : Placement} {a b : Machine} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq p q a b left right) (d : Decision) : decisionPointer p a d = decisionPointer q b d := by
  cases d <;> simp [decisionPointer,public_slot_address same]

end Discv5.NodeAdd.RISCV64
