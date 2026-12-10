import Proofs.Discv5NodeAddX86_64ReferenceProgress
import Proofs.Discv5NodeCountX86_64Trace

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

private theorem search_agrees (left right : Nat → Discv5.NodeFind.Slot) (needle : Nat → BitVec 8)
    (n start : Nat) (equal : ∀ i, start ≤ i → i < start+n →
      Discv5.NodeFind.qualifies needle (left i) = Discv5.NodeFind.qualifies needle (right i)) :
    Discv5.NodeFind.search left needle start n = Discv5.NodeFind.search right needle start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.NodeFind.search]
    rw [equal start (by omega) (by omega)]
    split
    · rfl
    · exact ih (start+1) (by intro i lower upper; exact equal i (by omega) (by omega))

theorem public_find_agrees {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : findIndex a left = findIndex b right := by
  unfold findIndex Discv5.NodeFind.reference
  rw [same.nodeId]
  apply search_agrees
  intro i _ upper
  have fields := same.slots i (by simpa using upper)
  unfold Slot.findView Discv5.NodeFind.qualifies
  dsimp only
  by_cases free : ((view a).slots i).marker = 0#8
  · simp [free,fields.marker.symm]
  · rw [fields.marker,fields.identifier free]

theorem public_counts_agree {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (bucket kind : Val) :
    countView a bucket kind = countView b bucket kind := by
  unfold countView Discv5.Reference.NodeCount.count
  apply Discv5.Model.NodeCount.X86_64.scanSlots_congr
  intro i inside
  have fields := same.slots i inside
  simp [Slot.countView,fields.marker,fields.bucket,fields.added]

theorem public_slot_address {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (i : Nat) :
    slotAddress (view a) i = slotAddress (view b) i := by
  simp only [slotAddress, Discv5.Reference.NodeCount.slotAddress, view, tableBase, same.stateAddress]

theorem public_ip_slots_agree {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : ipSlots (view a) = ipSlots (view b) := by
  unfold ipSlots
  apply List.map_congr_left
  intro i member
  have fields := same.slots i (List.mem_range.mp member)
  simp only [public_slot_address same, fields.marker, fields.bucket, fields.endpoint]

theorem public_fits_agree {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (ep : Discv5.ENREndpoint.Endpoint) (bucket excluded : Val) :
    fits (view a) ep bucket excluded = fits (view b) ep bucket excluded := by
  unfold fits
  rw [same.policy, public_ip_slots_agree same]

theorem public_endpoint_agrees {ga gb : Grants} {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right) :
    Discv5.ENREndpoint.reference (inputFields a) = Discv5.ENREndpoint.reference (inputFields b) := by
  obtain ⟨ip4,ip6,udp4,udp6,layoutA⟩ := entryA.endpointFields
  obtain ⟨ip4,ip6,udp4,udp6,layoutB⟩ := entryB.endpointFields
  exact Except.ok.inj ((udp_projection_eq layoutA).symm.trans (same.endpointProjection.trans (udp_projection_eq layoutB)))

theorem public_select_agrees {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (bucket : Val) (ep : Discv5.ENREndpoint.Endpoint) :
    selectFree (view a) bucket ep = selectFree (view b) bucket ep := by
  unfold selectFree
  have first := public_counts_agree same bucket 1
  have second := public_counts_agree same bucket 2
  unfold countView at first second
  rw [first, second]

theorem public_reference_agrees {ga gb : Grants} {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right) :
    reference (view a) (decodedRecord a left) = reference (view b) (decodedRecord b right) := by
  have endpoint := public_endpoint_agrees entryA entryB same
  by_cases reject : (Discv5.ENREndpoint.reference (inputFields a)).1 = 0#64
  · have rejectB : (Discv5.ENREndpoint.reference (inputFields b)).1 = 0#64 := by rwa [← endpoint]
    rw [rejected_reference entryA reject, rejected_reference entryB rejectB]
  · have acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64 := by rwa [← endpoint]
    by_cases self : (view a).localId = (decodedRecord a left).id
    · have chosenA := entryA.endpointFields
      have chosenB := entryB.endpointFields
      obtain ⟨_, _, _, _, layoutA⟩ := chosenA
      obtain ⟨_, _, _, _, layoutB⟩ := chosenB
      have selfB := self
      rw [same.localId, same.nodeId] at selfB
      unfold reference
      change (match udpProjection left with | .error _ => Decision.omit | .ok (_, _) => _) =
        (match udpProjection right with | .error _ => Decision.omit | .ok (_, _) => _)
      rw [udp_projection_eq layoutA, udp_projection_eq layoutB]
      simp only [self, selfB, or_true, if_true]
    · have nonself := self
      rw [same.localId, same.nodeId] at nonself
      have search := public_find_agrees same
      cases selected : findIndex a left with
      | none =>
        have absentB : findIndex b right = none := search.symm.trans selected
        rw [reference_absent entryA reject self selected, reference_absent entryB acceptedB nonself absentB,
          same.localId, same.nodeId]
        change (if fits (view a) (Discv5.ENREndpoint.reference (inputFields a)).2 _ _ then _ else _) =
          (if fits (view b) (Discv5.ENREndpoint.reference (inputFields b)).2 _ _ then _ else _)
        rw [endpoint, public_fits_agree same, public_select_agrees same]
        unfold inputFields at endpoint
        rw [endpoint]
      | some i =>
        have selectedB : findIndex b right = some i := search.symm.trans selected
        have inside : i < 442 := find_in_range (table := view a) (record := decodedRecord a left) selected
        have fields := same.slots i inside
        rw [reference_known entryA reject self selected, reference_known entryB acceptedB nonself selectedB,
          fields.sequence, same.sequence, fields.bucket, public_slot_address same]
        change (if _ && fits (view a) (Discv5.ENREndpoint.reference (inputFields a)).2 _ _ then _ else _) =
          (if _ && fits (view b) (Discv5.ENREndpoint.reference (inputFields b)).2 _ _ then _ else _)
        rw [endpoint, public_fits_agree same]
        unfold inputFields at endpoint
        rw [endpoint]

theorem public_decision_pointer {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (d : Decision) : decisionPointer a d = decisionPointer b d := by
  cases d <;> simp [decisionPointer, public_slot_address same]

theorem native_disclosure {ga gb : Grants} {a b ta tb : Cpu} {left right : EthLib.Networking.Enr.Enr}
    {ea eb : List Access} (entryA : Entry ga a left) (entryB : Entry gb b right)
    (same : PublicEq a b left right)
    (runA : Replay a.rip (continuation a) a ea ta) (runB : Replay b.rip (continuation b) b eb tb)
    (retA : ta.rip = continuation a) (retB : tb.rip = continuation b) : ta.regs.rax = tb.regs.rax := by
  rw [(completed_reference_pointer entryA runA retA).1, (completed_reference_pointer entryB runB retB).1,
    public_reference_agrees entryA entryB same, public_decision_pointer same]

end Discv5.NodeAdd.X86_64
