import Proofs.Discv5NodeAddRISCV64PublicSelection
import Proofs.Discv5NodeAddRISCV64PublicWrites
import Proofs.Discv5NodeAddRISCV64FunctionalContract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem return_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 324#64)) (pcB : v.regs.get? .PC = some (base + 324#64)) :
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      x.regs.get? .PC = some (continuation a) ∧ y.regs.get? .PC = some (continuation b) := by
  obtain ⟨f,tailA,runA,_,_,returnedA,_,_,_,_,_,exactA⟩ :=
    exit_node_add_exact entryA readyA.frame pcA readyA.stack readyA.saved
  obtain ⟨g,tailB,runB,_,_,returnedB,_,_,_,_,_,exactB⟩ :=
    exit_node_add_exact entryB readyB.frame pcB readyB.stack readyB.saved
  have stacks : u.regs.get? .x2 = v.regs.get? .x2 := by
    rw [readyA.stack,readyB.stack]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  refine ⟨f,g,tailA,runA,?_,returnedA,returnedB⟩
  rw [exactA,return_phase_public stacks,← exactB]
  exact runB

private theorem install_public {p q : Placement} {a b u v : Machine} {base marker bucket : Address} {i : Nat}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (row : i < 442) (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 198#64)) (pcB : v.regs.get? .PC = some (base + 198#64))
    (slotA : u.regs.get? .x19 = some (slotAddress (tableView p a) i))
    (slotB : v.regs.get? .x19 = some (slotAddress (tableView q b) i))
    (markA : u.regs.get? .x21 = some marker) (markB : v.regs.get? .x21 = some marker)
    (bucketA : u.regs.get? .x20 = some bucket) (bucketB : v.regs.get? .x20 = some bucket) :
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      x.regs.get? .PC = some (continuation a) ∧ y.regs.get? .PC = some (continuation b) := by
  obtain ⟨x,traceA,runA,_,_,exitA,_,_,_,_,_,_,_,postA,stackA,exactA⟩ :=
    install_write_return entryA readyA row pcA slotA markA bucketA
  obtain ⟨y,traceB,runB,_,_,exitB,_,_,_,_,_,_,_,postB,stackB,exactB⟩ :=
    install_write_return entryB readyB row pcB slotB markB bucketB
  have stacks : postA.regs.get? .x2 = postB.regs.get? .x2 := by
    rw [stackA,stackB]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  have trace : traceA = traceB := by
    rw [exactA,exactB,tail_writes_public same i,slot_return_public stacks,public_slot_address same i,
      same.scratch,same.stateAddress,same.refresh]
  refine ⟨x,y,traceA,runA,?_,exitA,exitB⟩
  rw [trace]
  exact runB

private theorem selection_return_public {p q : Placement} {a b u v : Machine} {base bucket : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 148#64)) (pcB : v.regs.get? .PC = some (base + 148#64))
    (labelA : u.regs.get? .x20 = some bucket) (labelB : v.regs.get? .x20 = some bucket)
    (platformA : CountPlatform p a base) (platformB : CountPlatform q b base) :
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      x.regs.get? .PC = some (continuation a) ∧ y.regs.get? .PC = some (continuation b) := by
  obtain ⟨x,y,pre,firstA,firstB,selectA,selectB,nextA,nextB,slotA,slotB,markA,markB,bucketA,bucketB⟩ :=
    selection_public entryA entryB same readyA readyB pcA pcB labelA labelB platformA platformB
  obtain ⟨m,branchA,stepA,_,frameA,locA,memA,_,outA,kindA,presentA,regA,_,exactA⟩ :=
    omit_or_clear entryA selectA.frame selectA.stack nextA slotA markA
  obtain ⟨n,branchB,stepB,_,frameB,locB,memB,_,outB,kindB,presentB,regB,_,exactB⟩ :=
    omit_or_clear entryB selectB.frame selectB.stack nextB slotB markB
  have guard : branchA = branchB := exactA.trans exactB.symm
  have postA := selectA.preserve frameA memA (presentA selectA.present)
    (fun r fixed => regA r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp))
  have postB := selectB.preserve frameB memB (presentB selectB.present)
    (fun r fixed => regB r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp))
  have first := firstA.append stepA
  have second := firstB.append stepB
  rw [← guard] at second
  cases selected : (selectedFree p a bucket).1 with
  | none =>
    rw [selected] at locA locB
    have retA : m.regs.get? .PC = some (base + 324#64) := by simpa [resultAddress] using locA
    have retB : n.regs.get? .PC = some (base + 324#64) := by simpa [resultAddress] using locB
    obtain ⟨z,w,tail,exitA,exitB,endA,endB⟩ := return_public entryA entryB same postA postB retA retB
    exact ⟨z,w,_,first.append exitA,second.append exitB,endA,endB⟩
  | some i =>
    have decision : selectFree (tableView p a) bucket (EndpointResult p a).2 =
        .install i ((selectedFree p a bucket).2.setWidth 8) (bucket.setWidth 8) (EndpointResult p a).2 := by
      rw [selected_free_decision, selected]
    have row : i < 442 := Discv5.NodeAdd.selected_in_range decision
    obtain ⟨_,_,nonzeroA,_⟩ := slot_region entryA row
    obtain ⟨_,_,nonzeroB,_⟩ := slot_region entryB row
    rw [selected] at locA locB outA outB
    change m.regs.get? .PC = some (if slotAddress (tableView p a) i = 0#64 then base + 324#64 else base + 198#64) at locA
    rw [if_neg nonzeroA] at locA
    change n.regs.get? .PC = some (if slotAddress (tableView q b) i = 0#64 then base + 324#64 else base + 198#64) at locB
    rw [if_neg nonzeroB] at locB
    obtain ⟨z,w,tail,exitA,exitB,endA,endB⟩ :=
      install_public entryA entryB same row postA postB locA locB outA outB kindA kindB
        ((regA .x20 (by simp)).trans bucketA) ((regB .x20 (by simp)).trans bucketB)
    exact ⟨z,w,_,first.append exitA,second.append exitB,endA,endB⟩

theorem completed_absent_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {trace ea eb : List Access}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (accept : (EndpointResult p a).1 ≠ 0) (fitA : FitsPlatform p a base) (fitB : FitsPlatform q b base)
    (countA : CountPlatform p a base) (countB : CountPlatform q b base)
    (runA : AfterPublicSearch p a u base left trace) (runB : AfterPublicSearch q b v base right trace)
    (absent : selectedSlot p a left = none) (doneA : Completed base a ta ea) (doneB : Completed base b tb eb) :
    ea = eb := by
  obtain ⟨m,n,first,headA,headB,readyA,readyB,pcA,pcB⟩ :=
    absent_public entryA entryB same runA runB absent
  obtain ⟨x,y,filter,filterA,filterB,postA,postB,nextA,nextB,bucketA,bucketB⟩ :=
    fresh_fits_public entryA entryB same accept readyA readyB pcA pcB fitA fitB
  let bucket := bucketValue p a left
  let permit := fits (tableView p a) (EndpointResult p a).2 bucket 0
  have labels : bucket = bucketValue q b right := by
    unfold bucket bucketValue
    rw [same.localId,same.nodeId]
  rw [← labels] at bucketB
  change x.regs.get? .PC = some (if permit then base + 148#64 else base + 324#64) at nextA
  change y.regs.get? .PC = some (if permit then base + 148#64 else base + 324#64) at nextB
  have tail : ∃ z w events, Replay base (continuation a) x events z ∧ Replay base (continuation b) y events w ∧
      z.regs.get? .PC = some (continuation a) ∧ w.regs.get? .PC = some (continuation b) := by
    cases decision : permit
    · simp only [decision,Bool.false_eq_true,if_false] at nextA nextB
      exact return_public entryA entryB same postA postB nextA nextB
    · simp only [decision,if_true] at nextA nextB
      exact selection_return_public entryA entryB same postA postB nextA nextB bucketA bucketB countA countB
  obtain ⟨z,w,rest,tailA,tailB,retA,retB⟩ := tail
  rw [doneA.1.completed_trace_eq (headA.append (filterA.append tailA)) doneA.2 retA,
      doneB.1.completed_trace_eq (headB.append (filterB.append tailB)) doneB.2 retB]

end Discv5.NodeAdd.RISCV64
