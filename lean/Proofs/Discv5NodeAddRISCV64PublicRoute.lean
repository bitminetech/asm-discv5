import Proofs.Discv5NodeAddRISCV64PublicFits
import Proofs.Discv5NodeAddRISCV64Route
import Proofs.Discv5NodeAddRISCV64PublicEndpoint
import Proofs.Discv5NodeAddRISCV64PublicFind
import Proofs.Discv5NodeAddRISCV64PublicBucket

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

structure AfterPublicSearch (p : Placement) (a u : Machine) (base : Address)
    (enr : EthLib.Networking.Enr.Enr) (trace : List Access) : Prop where
  ran : Replay base (continuation a) a trace u
  ready : PreparedState p a u
  pc : u.regs.get? .PC = some (resumePC base 76)
  value : u.regs.get? .x10 = some (((selectedSlot p a enr).map (slotAddress (tableView p a))).getD 0)

theorem search_route_public {p q : Placement} {a b : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (accept : (EndpointResult p a).1 ≠ 0) (remote : (tableView p a).localId ≠ (decodedRecord p a left).id) :
    ∃ u v trace, AfterPublicSearch p a u base left trace ∧ AfterPublicSearch q b v base right trace := by
  have acceptB : (EndpointResult q b).1 ≠ 0 := fun zero =>
    accept ((congrArg Prod.fst (public_endpoint_agrees entryA entryB same)).trans zero)
  have remoteB : (tableView q b).localId ≠ (decodedRecord q b right).id := fun hits =>
    remote (same.localId.trans (hits.trans same.nodeId.symm))
  obtain ⟨sa, epA, prepA, _, readyA, firstPCA, _, _, enda, evA, endpointA, exactA⟩ := endpoint_checked_exact entryA
  obtain ⟨sb, epB, prepB, _, readyB, firstPCB, _, _, endb, evB, endpointB, exactB⟩ := endpoint_checked_exact entryB
  rw [if_neg accept] at firstPCA
  rw [if_neg acceptB] at firstPCB
  obtain ⟨xa, idsA, compareA, _, checkedA, nextA, _, _, ea, bytesA, leafA, doneA, traceA⟩ :=
    identity_checked_exact entryA readyA firstPCA
  obtain ⟨xb, idsB, compareB, _, checkedB, nextB, _, _, eb, bytesB, leafB, doneB, traceB⟩ :=
    identity_checked_exact entryB readyB firstPCB
  rw [if_neg remote] at nextA
  rw [if_neg remoteB] at nextB
  obtain ⟨u, findA, searchA, _, foundA, lastA, valA, _, queryA, childA, resultA, loansA, frameA, actualA⟩ :=
    search_checked_exact entryA checkedA nextA
  obtain ⟨v, findB, searchB, _, foundB, lastB, valB, _, queryB, childB, resultB, loansB, frameB, actualB⟩ :=
    search_checked_exact entryB checkedB nextB
  have head := exactA.trans ((endpoint_phase_public entryA entryB same endpointA endpointB).trans exactB.symm)
  have middle := traceA.trans ((identity_phase_public entryA entryB same readyA readyB firstPCA firstPCB leafA leafB doneA doneB).trans traceB.symm)
  have tail := actualA.trans ((search_phase_public entryA entryB same checkedA checkedB nextA nextB
    loansA loansB frameA frameB childA childB resultA resultB).trans actualB.symm)
  refine ⟨u, v, epA ++ (idsA ++ findA), ⟨prepA.append (compareA.append searchA), foundA, lastA, valA⟩, ?_⟩
  rw [head, middle, tail]
  exact ⟨prepB.append (compareB.append searchB), foundB, lastB, valB⟩

theorem known_sequence_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {trace : List Access} {i : Nat}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (runA : AfterPublicSearch p a u base left trace) (runB : AfterPublicSearch q b v base right trace)
    (selected : selectedSlot p a left = some i) :
    let target := if ((tableView p a).slots i).sequence.toNat < left.seq.toNat then base + 98#64 else base + 324#64
    ∃ x y events, Replay base (continuation a) a events x ∧ Replay base (continuation b) b events y ∧
      PreparedState p a x ∧ PreparedState q b y ∧
      x.regs.get? .PC = some target ∧ y.regs.get? .PC = some target ∧
      x.regs.get? .x19 = some (slotAddress (tableView p a) i) ∧ y.regs.get? .x19 = some (slotAddress (tableView q b) i) := by
  have selectedB : selectedSlot q b right = some i := (public_find_agrees same).symm.trans selected
  have valueA := runA.value
  have valueB := runB.value
  rw [selected] at valueA
  rw [selectedB] at valueB
  obtain ⟨x, guardA, runGuardA, _, readyA, pcA, slotA, _, _, exactA⟩ :=
    known_sequence entryA runA.ready runA.pc selected valueA
  obtain ⟨y, guardB, runGuardB, _, readyB, pcB, slotB, _, _, exactB⟩ :=
    known_sequence entryB runB.ready runB.pc selectedB valueB
  have decisions := (same.slots i (selected_slot_bound selected)).sequence
  rw [← decisions, ← same.sequence] at pcB
  have guards : guardA = guardB := by
    rw [exactA, exactB, public_slot_address same, same.enrAddress]
  refine ⟨x,y,trace ++ guardA,runA.ran.append runGuardA,?_,readyA,readyB,pcA,pcB,slotA,slotB⟩
  rw [guards]
  exact runB.ran.append runGuardB

theorem stale_sequence_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {trace ea eb : List Access} {i : Nat}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (runA : AfterPublicSearch p a u base left trace) (runB : AfterPublicSearch q b v base right trace)
    (selected : selectedSlot p a left = some i) (stale : left.seq.toNat ≤ ((tableView p a).slots i).sequence.toNat)
    (doneA : Completed base a ta ea) (doneB : Completed base b tb eb) : ea = eb := by
  obtain ⟨x,y,pre,headA,headB,readyA,readyB,pcA,pcB,_,_⟩ :=
    known_sequence_public entryA entryB same runA runB selected
  rw [if_neg (Nat.not_lt.mpr stale)] at pcA pcB
  obtain ⟨f, tailA, exitA, _, _, returnedA, _, _, _, _, _, suffixA⟩ :=
    exit_node_add_exact entryA readyA.frame pcA readyA.stack readyA.saved
  obtain ⟨g, tailB, exitB, _, _, returnedB, _, _, _, _, _, suffixB⟩ :=
    exit_node_add_exact entryB readyB.frame pcB readyB.stack readyB.saved
  have stacks : x.regs.get? .x2 = y.regs.get? .x2 := by
    rw [readyA.stack, readyB.stack]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  have tails := suffixA.trans ((return_phase_public (a := a) (b := b) (base := base) stacks).trans suffixB.symm)
  rw [doneA.1.completed_trace_eq (headA.append exitA) doneA.2 returnedA,
    doneB.1.completed_trace_eq (headB.append exitB) doneB.2 returnedB, tails]

theorem known_fits_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {i : Nat}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (acceptA : (EndpointResult p a).1 ≠ 0) (fit : i < 442)
    (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 98#64)) (pcB : v.regs.get? .PC = some (base + 98#64))
    (slotA : u.regs.get? .x19 = some (slotAddress (tableView p a) i))
    (slotB : v.regs.get? .x19 = some (slotAddress (tableView q b) i))
    (platformA : FitsPlatform p a base) (platformB : FitsPlatform q b base) :
    let permit := fits (tableView p a) (EndpointResult p a).2 (((tableView p a).slots i).bucket.zeroExtend 64)
      (slotAddress (tableView p a) i)
    let target := if permit then base + 248#64 else base + 324#64
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      PreparedState p a x ∧ PreparedState q b y ∧
      x.regs.get? .PC = some target ∧ y.regs.get? .PC = some target ∧
      x.regs.get? .x19 = some (slotAddress (tableView p a) i) ∧ y.regs.get? .x19 = some (slotAddress (tableView q b) i) := by
  have endpoints : EndpointResult p a = EndpointResult q b := public_endpoint_agrees entryA entryB same
  have acceptB : (EndpointResult q b).1 ≠ 0 := fun zero => acceptA ((congrArg Prod.fst endpoints).trans zero)
  have buckets := (same.slots i fit).bucket
  have slots := public_slot_address same i
  have permits : fits (tableView p a) (EndpointResult p a).2 (((tableView p a).slots i).bucket.zeroExtend 64)
        (slotAddress (tableView p a) i) =
      fits (tableView q b) (EndpointResult q b).2 (((tableView q b).slots i).bucket.zeroExtend 64)
        (slotAddress (tableView q b) i) := by
    rw [public_fits_agrees same, buckets, slots, ← endpoints]
  obtain ⟨x, traceA, runA, _, postA, targetA, _, selectedA, _, inA, outA, childA, callA, linkA, exactA⟩ :=
    route_known_fits_exact entryA readyA acceptA fit pcA slotA platformA
  obtain ⟨y, traceB, runB, _, postB, targetB, _, selectedB, _, inB, outB, childB, callB, linkB, exactB⟩ :=
    route_known_fits_exact entryB readyB acceptB fit pcB slotB platformB
  have labelB := callB.bucketReg
  rw [← buckets] at labelB
  have excludedB := callB.excludedReg
  rw [← slots] at excludedB
  have inner := fits_public entryA entryB same callA.loans callB.loans callA.ready callB.ready
    callA.bucketReg labelB callA.excludedReg excludedB (linkA.trans linkB.symm) callA.child callB.child callA.done callB.done
  have traces : traceA = traceB := by rw [exactA, exactB, inner, permits, slots]
  rw [← permits] at targetB
  refine ⟨x,y,traceA,runA,?_,postA,postB,targetA,targetB,selectedA,selectedB⟩
  rw [traces]
  exact runB

theorem absent_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {trace : List Access}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (runA : AfterPublicSearch p a u base left trace) (runB : AfterPublicSearch q b v base right trace)
    (absent : selectedSlot p a left = none) :
    ∃ x y events, Replay base (continuation a) a events x ∧ Replay base (continuation b) b events y ∧
      PreparedState p a x ∧ PreparedState q b y ∧
      x.regs.get? .PC = some (base + 122#64) ∧ y.regs.get? .PC = some (base + 122#64) := by
  have absentB : selectedSlot q b right = none := (public_find_agrees same).symm.trans absent
  have valueA := runA.value
  have valueB := runB.value
  rw [absent] at valueA
  rw [absentB] at valueB
  obtain ⟨x, guardA, presentA, branchA, _, frameA, nextA, _, memA, keptA, _, exactA⟩ :=
    found_branch entryA runA.ready.frame runA.ready.stack runA.pc valueA
  obtain ⟨y, guardB, presentB, branchB, _, frameB, nextB, _, memB, keptB, _, exactB⟩ :=
    found_branch entryB runB.ready.frame runB.ready.stack runB.pc valueB
  have guards : guardA = guardB := exactA.trans exactB.symm
  refine ⟨x,y,trace ++ guardA,runA.ran.append branchA,?_,?_,?_,nextA,nextB⟩
  · rw [guards]
    exact runB.ran.append branchB
  · exact runA.ready.preserve frameA memA (presentA runA.ready.present)
      (fun r fixed => keptA r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp))
  · exact runB.ready.preserve frameB memB (presentB runB.ready.present)
      (fun r fixed => keptB r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp))


theorem fresh_fits_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (acceptA : (EndpointResult p a).1 ≠ 0)
    (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 122#64)) (pcB : v.regs.get? .PC = some (base + 122#64))
    (platformA : FitsPlatform p a base) (platformB : FitsPlatform q b base) :
    let permit := fits (tableView p a) (EndpointResult p a).2 (bucketValue p a left) 0
    let target := if permit then base + 148#64 else base + 324#64
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      PreparedState p a x ∧ PreparedState q b y ∧
      x.regs.get? .PC = some target ∧ y.regs.get? .PC = some target ∧
      x.regs.get? .x20 = some (bucketValue p a left) ∧ y.regs.get? .x20 = some (bucketValue q b right) := by
  have endpoints : EndpointResult p a = EndpointResult q b := public_endpoint_agrees entryA entryB same
  have acceptB : (EndpointResult q b).1 ≠ 0 := fun zero => acceptA ((congrArg Prod.fst endpoints).trans zero)
  have labels : bucketValue p a left = bucketValue q b right := by
    unfold bucketValue
    rw [same.localId, same.nodeId]
  have permits : fits (tableView p a) (EndpointResult p a).2 (bucketValue p a left) 0 =
      fits (tableView q b) (EndpointResult q b).2 (bucketValue q b right) 0 := by
    rw [public_fits_agrees same, labels, ← endpoints]
  obtain ⟨x, traceA, runA, _, postA, targetA, valueA, _, _,
      _, _, bucketA, cbA, _, _, fitsA, cfA, linkA, exactA⟩ :=
    route_new_fits entryA readyA acceptA pcA platformA
  obtain ⟨y, traceB, runB, _, postB, targetB, valueB, _, _,
      _, _, bucketB, cbB, _, _, fitsB, cfB, linkB, exactB⟩ :=
    route_new_fits entryB readyB acceptB pcB platformB
  obtain ⟨loanA, leftA, rightA, spA, lrA, entryBucketA, doneBucketA⟩ := cbA
  obtain ⟨loanB, leftB, rightB, spB, lrB, entryBucketB, doneBucketB⟩ := cbB
  have bucketTrace := bucket_public entryA entryB same loanA loanB leftA leftB rightA rightB spA spB
    (lrA.trans lrB.symm) entryBucketA entryBucketB doneBucketA doneBucketB
  have labelB := cfB.bucketReg
  rw [← labels] at labelB
  have inner := fits_public entryA entryB same cfA.loans cfB.loans cfA.ready cfB.ready
    cfA.bucketReg labelB cfA.excludedReg cfB.excludedReg (linkA.trans linkB.symm) cfA.child cfB.child cfA.done cfB.done
  have traces : traceA = traceB := by rw [exactA, exactB, inner, bucketTrace, same.scratch]
  rw [← permits] at targetB
  refine ⟨x,y,traceA,runA,?_,postA,postB,targetA,targetB,valueA,valueB⟩
  rw [traces]
  exact runB

end Discv5.NodeAdd.RISCV64
