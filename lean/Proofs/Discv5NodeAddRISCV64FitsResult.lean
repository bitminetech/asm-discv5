import Proofs.Discv5NodeAddRISCV64FitsEntry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem StackFrame.stateWord {p : Placement} {s t : Machine} {base : Address} {off : Nat}
    {enr : EthLib.Networking.Enr.Enr} (stackOnly : StackFrame p s t) (entry : Entry p s base enr)
    (width : off + 8 ≤ 2096) :
    mappedBytes (view p t) (stateBase p s + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) (stateBase p s + BitVec.ofNat 64 off) 8 := by
  apply mappedBytes_congr_at
  intro i fit
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have address := offset_in_region (entry.readValid (stateHeader p s) (by simp [readRegions]))
    (show off + i < 2096 by omega)
  exact stackOnly.byte entry ⟨stateHeader p s,by simp [readRegions],address⟩
    (fun stack => entry.stackApart (stateHeader p s) (by simp) _ stack address)

theorem StackFrame.slotWord {p : Placement} {s t : Machine} {base : Address} {i off : Nat}
    {enr : EthLib.Networking.Enr.Enr} (stackOnly : StackFrame p s t) (entry : Entry p s base enr)
    (fit : i < 442) (width : off + 8 ≤ 448) :
    mappedBytes (view p t) (slotAddress (tableView p s) i + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) (slotAddress (tableView p s) i + BitVec.ofNat 64 off) 8 := by
  apply mappedBytes_congr_at
  intro j valid
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact stackOnly.slotByte entry fit (show off + j < 448 by omega)

theorem fits_policy {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FitsLoans p s t) : Discv5.IPFits.RISCV64.policy p t = (tableView p s).policy := by
  change Discv5.IPFits.RISCV64.policy p t = Discv5.IPFits.RISCV64.policy p s
  unfold Discv5.IPFits.RISCV64.policy
  dsimp only
  rw [loans.state]
  have byte := fun n => stackOnly.stateWord (off := n) entry
  rw [byte 2064 (by decide),byte 2056 (by decide),byte 2072 (by decide),byte 2080 (by decide),byte 2088 (by decide)]
  rfl

theorem fits_candidate {p : Placement} {s t : Machine} {ep : Discv5.ENREndpoint.Endpoint}
    (loans : FitsLoans p s t) (readback : readEndpoint (view p t) (endpointBuffer s).base = ep) :
    Discv5.IPFits.RISCV64.candidate p t = subnetEndpoint ep := by
  rw [← readback]
  unfold Discv5.IPFits.RISCV64.candidate
  rw [loans.candidate]
  rfl

theorem fits_family {p : Placement} {s t : Machine} (loans : FitsLoans p s t)
    (readback : readEndpoint (view p t) (endpointBuffer s).base = (EndpointResult p s).2)
    (accepted : (EndpointResult p s).1 ≠ 0#64) :
    (Discv5.IPFits.RISCV64.candidate p t).family = 4 ∨
      (Discv5.IPFits.RISCV64.candidate p t).family = 6 := by
  rw [fits_candidate loans readback]
  let fields := Discv5.ENREndpoint.RISCV64.fields (view p s) (enrBase s)
  change (Discv5.ENREndpoint.reference fields).1 ≠ 0#64 at accepted
  change (subnetEndpoint (Discv5.ENREndpoint.reference fields).2).family = 4 ∨
    (subnetEndpoint (Discv5.ENREndpoint.reference fields).2).family = 6
  by_cases ipv4 : Discv5.ENREndpoint.accepts4 fields = true
  · exact .inl (by simp [Discv5.ENREndpoint.reference,ipv4,subnetEndpoint])
  · by_cases ipv6 : Discv5.ENREndpoint.accepts6 fields = true
    · exact .inr (by simp [Discv5.ENREndpoint.reference,ipv4,ipv6,subnetEndpoint])
    · exact (accepted (by simp [Discv5.ENREndpoint.reference,ipv4,ipv6])).elim

theorem fits_slot {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FitsLoans p s t) (fit : i < 442) :
    Discv5.IPFits.RISCV64.slot p t i =
      ⟨slotAddress (tableView p s) i,((tableView p s).slots i).marker != 0,((tableView p s).slots i).bucket,
        subnetEndpoint ((tableView p s).slots i).endpoint⟩ := by
  have location : Discv5.IPFits.RISCV64.slotBase p t i = slotAddress (tableView p s) i := by
    have table : Discv5.IPFits.RISCV64.tableBase p t = tableBase p s := congrArg Region.base loans.table
    unfold Discv5.IPFits.RISCV64.slotBase
    rw [table]
    change tableBase p s + BitVec.ofNat 64 (i * 448) = tableBase p s + BitVec.ofNat 64 (448 * i)
    rw [Nat.mul_comm i]
  unfold Discv5.IPFits.RISCV64.slot
  dsimp only
  rw [location]
  unfold Discv5.IPFits.RISCV64.endpoint Discv5.IPLAN.RISCV64.family Discv5.IPLAN.RISCV64.address
  simp only [BitVec.add_assoc]
  rw [show (72#64) + 8#64 = BitVec.ofNat 64 80 from rfl,
    show (72#64) + 16#64 = BitVec.ofNat 64 88 from rfl,
    show (72#64) + 24#64 = BitVec.ofNat 64 96 from rfl]
  rw [stackOnly.slotByte entry fit (j := 104) (by decide),
    stackOnly.slotByte entry fit (j := 105) (by decide),
    stackOnly.slotWord entry fit (off := 80) (by decide),
    stackOnly.slotWord entry fit (off := 88) (by decide),
    stackOnly.slotWord entry fit (off := 96) (by decide)]
  change (⟨_,_,_,⟨_,⟨_,_⟩⟩⟩ : Discv5.IPFits.Slot) = _
  unfold tableView slotView subnetEndpoint readEndpoint
  dsimp only
  simp only [BitVec.add_assoc]
  rfl

theorem fits_slots {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FitsLoans p s t) :
    (List.ofFn (fun i : Fin Discv5.IPFits.RISCV64.slots => Discv5.IPFits.RISCV64.slot p t i.val)) =
      ipSlots (tableView p s) := by
  apply List.ext_getElem
  · unfold ipSlots
    rw [List.length_ofFn,List.length_map,List.length_range]
    rfl
  · intro i left right
    rw [List.getElem_ofFn]
    have fit : i < 442 := by
      change i < (List.map _ (List.range Discv5.Reference.NodeCount.slots)).length at right
      rw [List.length_map,List.length_range] at right
      exact right
    unfold ipSlots
    simp only [List.getElem_map,List.getElem_range]
    exact fits_slot entry stackOnly loans fit

theorem fits_result {p : Placement} {s t : Machine} {base bucket excluded : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (loans : FitsLoans p s t)
    (readback : readEndpoint (view p t) (endpointBuffer s).base = (EndpointResult p s).2)
    (label : t.regs.get? .x12 = some bucket) (exclude : t.regs.get? .x13 = some excluded) :
    (Discv5.IPFits.RISCV64.result p t != 0#64) =
      fits (tableView p s) (EndpointResult p s).2 bucket excluded := by
  unfold Discv5.IPFits.RISCV64.result fits
  rw [fits_policy entry stackOnly loans,fits_candidate loans readback,fits_slots entry stackOnly loans,label,exclude]
  rfl

end Discv5.NodeAdd.RISCV64
