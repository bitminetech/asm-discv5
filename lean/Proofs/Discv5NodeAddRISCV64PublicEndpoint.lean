import Proofs.Discv5NodeAddRISCV64NativeEvent
import Proofs.Discv5NodeAddRISCV64PublicReference
import Proofs.Discv5NodeAddRISCV64Prelude
import Proofs.Discv5NodeAddRISCV64Return
import Proofs.Discv5NodeAddRISCV64EndpointSafety
import Proofs.Discv5NodeAddRISCV64LocalStackSafety

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement observe)
open Discv5.ENREndpoint.RISCV64 (Observation)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem endpoint_public {p q : Placement} {a b : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right) {ta tb : Machine} {ea eb : List Observation}
    (runA : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p a base) ta ea)
    (runB : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered q b base) tb eb) :
    ea = eb := by
  let u := endpointEntered p a base
  let v := endpointEntered q b base
  obtain ⟨_, fa, pcA, linkA⟩ := endpoint_prepared entryA
  obtain ⟨_, fb, pcB, linkB⟩ := endpoint_prepared entryB
  obtain ⟨_, _, inA, outA, _, _, _⟩ := endpoint_registers entryA
  obtain ⟨_, _, inB, outB, _, _, _⟩ := endpoint_registers entryB
  have srcA : Discv5.ENREndpoint.RISCV64.source u = enrBase a := by
    change ((endpointEntered p a base).regs.get? .x10).getD 0 = _
    rw [inA]; rfl
  have srcB : Discv5.ENREndpoint.RISCV64.source v = enrBase b := by
    change ((endpointEntered q b base).regs.get? .x10).getD 0 = _
    rw [inB]; rfl
  have fieldsA : Discv5.ENREndpoint.RISCV64.fields (endpointPlacement p u).mapping
      (Discv5.ENREndpoint.RISCV64.source u) = endpointFields p a := by
    rw [srcA]
    exact endpoint_fields_unchanged entryA fa
  have fieldsB : Discv5.ENREndpoint.RISCV64.fields (endpointPlacement q v).mapping
      (Discv5.ENREndpoint.RISCV64.source v) = endpointFields q b := by
    rw [srcB]
    exact endpoint_fields_unchanged entryB fb
  have policy : Discv5.ENREndpoint.RISCV64.PublicEq u v
      (endpointPlacement p u) (endpointPlacement q v) := by
    refine ⟨?_, ?_, srcA.trans (same.enrAddress.trans srcB.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ((endpointEntered p a base).regs.get? .PC).getD 0 = ((endpointEntered q b base).regs.get? .PC).getD 0
      rw [pcA,pcB]
    · change ((endpointEntered p a base).regs.get? .x1).getD 0 = ((endpointEntered q b base).regs.get? .x1).getD 0
      rw [linkA,linkB]
    · change ((endpointEntered p a base).regs.get? .x11).getD 0 = ((endpointEntered q b base).regs.get? .x11).getD 0
      rw [outA,outB]
      change stackPointer a - 144#64 + 112#64 = stackPointer b - 144#64 + 112#64
      rw [same.sp]
    · rw [fieldsA,fieldsB]
      exact same.layout4
    · rw [fieldsA,fieldsB]
      exact same.layout6
    · rw [fieldsA,fieldsB]
      exact same.specific6
    · rw [fieldsA,fieldsB]
      exact same.inherit4
    · rw [fieldsA,fieldsB]
      exact same.nonzero4
    · rw [fieldsA,fieldsB]
      exact same.nonzero6
  exact (RISCV64.discv5_enr_endpoint.equal.publicTrace _ _ u v ta tb ea eb
    (endpoint_entry entryA) (endpoint_entry entryB) policy runA runB).1

theorem prologue_public {p q : Placement} {a b : Machine} {base : Address}
    (stack : stackPointer a = stackPointer b) (n : Nat) (fit : n ≤ 13) :
    prologueTrace p a base n fit = prologueTrace q b base n fit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : SiteIndex := ⟨n+1,by have : sites.length = 125 := rfl; omega⟩
    obtain ⟨_,_,op⟩ := spill_opcode n (by omega) i rfl
    have sameSP : (pushState p a base n).regs.get? .x2 = (pushState q b base n).regs.get? .x2 := by
      rw [push_sp, push_sp]
      change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
      rw [stack]
    have data : effectiveAddress (pushState p a base n) (siteAt i) =
        effectiveAddress (pushState q b base n) (siteAt i) := by
      unfold effectiveAddress
      rw [op]
      change ((pushState p a base n).regs.get? .x2).getD 0 + _ =
        ((pushState q b base n).regs.get? .x2).getD 0 + _
      rw [sameSP]
    rw [prologueTrace,prologueTrace,ih (by omega)]
    change _ ++ [observed (pushState p a base n) (slotPC base n) (siteAt i)] =
      _ ++ [observed (pushState q b base n) (slotPC base n) (siteAt i)]
    unfold observed
    rw [data]

theorem epilogue_public {a b u v : Machine} {base : Address}
    (stack : u.regs.get? .x2 = v.regs.get? .x2) (n : Nat) (fit : n ≤ 13) :
    epilogueTrace a u base n fit = epilogueTrace b v base n fit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i := restoreIndex n (by omega)
    obtain ⟨_,_,op⟩ := restore_opcode n (by omega) i rfl
    have sameSP : (restored a u base n).regs.get? .x2 = (restored b v base n).regs.get? .x2 :=
      (restored_keep a u base n .x2 (.inl rfl)).trans (stack.trans (restored_keep b v base n .x2 (.inl rfl)).symm)
    have data : effectiveAddress (restored a u base n) (siteAt i) =
        effectiveAddress (restored b v base n) (siteAt i) := by
      unfold effectiveAddress
      rw [op]
      change ((restored a u base n).regs.get? .x2).getD 0 + _ =
        ((restored b v base n).regs.get? .x2).getD 0 + _
      rw [sameSP]
    rw [epilogueTrace,epilogueTrace,ih (by omega)]
    change _ ++ [observed (restored a u base n) (sitePC base i) (siteAt i)] =
      _ ++ [observed (restored b v base n) (sitePC base i) (siteAt i)]
    unfold observed
    rw [data]

theorem endpoint_phase_public {p q : Placement} {a b : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right)
    {ta tb : Machine} {ea eb : List Discv5.ENREndpoint.RISCV64.Observation}
    (runA : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p a base) ta ea)
    (runB : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered q b base) tb eb) :
    endpointPrologueTrace p a base ++ (ea.map endpointAccess ++ [quietEvent base endpointStatus]) =
      endpointPrologueTrace q b base ++ (eb.map endpointAccess ++ [quietEvent base endpointStatus]) := by
  unfold endpointPrologueTrace
  rw [prologue_public (p := p) (q := q) (base := base) same.sp 13 (by decide),
    endpoint_public entryA entryB same runA runB]

theorem return_phase_public {a b u v : Machine} {base : Address}
    (stack : u.regs.get? .x2 = v.regs.get? .x2) :
    nodeAddReturnTrace a u base = nodeAddReturnTrace b v base := by
  unfold nodeAddReturnTrace
  rw [epilogue_public (a := a) (b := b) (base := base) stack 13 (by decide)]

theorem rejected_endpoint_public {p q : Placement} {a b ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {ea eb : List Discv5.Bucket.RISCV64.Access}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right) (rejected : (EndpointResult p a).1 = 0)
    (doneA : Completed base a ta ea) (doneB : Completed base b tb eb) : ea = eb := by
  have rejectedB : (EndpointResult q b).1 = 0 :=
    (congrArg Prod.fst (public_endpoint_agrees entryA entryB same)).symm.trans rejected
  obtain ⟨u, headA, runA, _, readyA, pcA, _, _, childA, eventsA, callA, exactA⟩ := endpoint_checked_exact entryA
  obtain ⟨v, headB, runB, _, readyB, pcB, _, _, childB, eventsB, callB, exactB⟩ := endpoint_checked_exact entryB
  rw [if_pos rejected] at pcA
  rw [if_pos rejectedB] at pcB
  obtain ⟨f, tailA, exitA, _, _, returnedA, _, _, _, _, _, suffixA⟩ :=
    exit_node_add_exact entryA readyA.frame pcA readyA.stack readyA.saved
  obtain ⟨g, tailB, exitB, _, _, returnedB, _, _, _, _, _, suffixB⟩ :=
    exit_node_add_exact entryB readyB.frame pcB readyB.stack readyB.saved
  have heads : headA = headB := exactA.trans ((endpoint_phase_public entryA entryB same callA callB).trans exactB.symm)
  have stacks : u.regs.get? .x2 = v.regs.get? .x2 := by
    rw [readyA.stack, readyB.stack]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  have tails : tailA = tailB := suffixA.trans ((return_phase_public (a := a) (b := b) (base := base) stacks).trans suffixB.symm)
  rw [doneA.1.completed_trace_eq (runA.append exitA) doneA.2 returnedA,
    doneB.1.completed_trace_eq (runB.append exitB) doneB.2 returnedB, heads, tails]

theorem identity_phase_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {ea eb : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right) (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 46#64)) (pcB : v.regs.get? .PC = some (base + 46#64))
    (leafA : Discv5.Requirements.ByteEqual.RISCV64.Entry (Discv5.Bucket.RISCV64.view p (equalEntered p a u base)) (equalEntered p a u base))
    (leafB : Discv5.Requirements.ByteEqual.RISCV64.Entry (Discv5.Bucket.RISCV64.view q (equalEntered q b v base)) (equalEntered q b v base))
    (callA : Discv5.Requirements.ByteEqual.RISCV64.Completed (equalEntered p a u base) ta ea)
    (callB : Discv5.Requirements.ByteEqual.RISCV64.Completed (equalEntered q b v base) tb eb) :
    (identityPrepareTrace a base ++ ea.map identityAccess) ++ identityBranchTrace base =
      (identityPrepareTrace b base ++ eb.map identityAccess) ++ identityBranchTrace base := by
  obtain ⟨_, lhsA, rhsA, countA⟩ := equal_registers (p := p) (base := base) readyA.stack
  obtain ⟨_, lhsB, rhsB, countB⟩ := equal_registers (p := q) (base := base) readyB.stack
  obtain ⟨_, _, startA, linkA⟩ := equal_prepared entryA readyA.frame pcA readyA.context readyA.enr readyA.stack
  obtain ⟨_, _, startB, linkB⟩ := equal_prepared entryB readyB.frame pcB readyB.context readyB.enr readyB.stack
  have pub : Discv5.Requirements.ByteEqual.RISCV64.PublicEq (equalEntered p a u base) (equalEntered q b v base) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ((equalEntered p a u base).regs.get? .PC).getD 0 = ((equalEntered q b v base).regs.get? .PC).getD 0
      rw [startA, startB]
    · change ((equalEntered p a u base).regs.get? .x10).getD 0 = ((equalEntered q b v base).regs.get? .x10).getD 0
      rw [lhsA, lhsB, same.stateAddress]
    · change ((equalEntered p a u base).regs.get? .x11).getD 0 = ((equalEntered q b v base).regs.get? .x11).getD 0
      rw [rhsA, rhsB, same.enrAddress]
    · change (((equalEntered p a u base).regs.get? .x12).getD 0).toNat = (((equalEntered q b v base).regs.get? .x12).getD 0).toNat
      rw [countA, countB]
    · change ((equalEntered p a u base).regs.get? .x1).getD 0 = ((equalEntered q b v base).regs.get? .x1).getD 0
      rw [linkA, linkB]
  have childTrace := RISCV64.discv5_equal.equal.publicTrace _ _ _ _ ta tb ea eb leafA leafB pub callA callB
  rw [childTrace]
  unfold identityPrepareTrace
  rw [same.scratch]

theorem rejected_self_public {p q : Placement} {a b ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {ea eb : List Discv5.Bucket.RISCV64.Access}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (valid : (EndpointResult p a).1 ≠ 0) (self : (tableView p a).localId = (decodedRecord p a left).id)
    (doneA : Completed base a ta ea) (doneB : Completed base b tb eb) : ea = eb := by
  have validB : (EndpointResult q b).1 ≠ 0 := fun zero =>
    valid ((congrArg Prod.fst (public_endpoint_agrees entryA entryB same)).trans zero)
  have selfB : (tableView q b).localId = (decodedRecord q b right).id :=
    same.localId.symm.trans (self.trans same.nodeId)
  obtain ⟨u, headA, runA, _, readyA, pcA, _, _, childA, eventsA, callA, exactA⟩ := endpoint_checked_exact entryA
  obtain ⟨v, headB, runB, _, readyB, pcB, _, _, childB, eventsB, callB, exactB⟩ := endpoint_checked_exact entryB
  rw [if_neg valid] at pcA
  rw [if_neg validB] at pcB
  obtain ⟨x, midA, eqA, _, comparedA, retA, _, _, exA, traceA, leafA, compareA, identityA⟩ :=
    identity_checked_exact entryA readyA pcA
  obtain ⟨y, midB, eqB, _, comparedB, retB, _, _, exB, traceB, leafB, compareB, identityB⟩ :=
    identity_checked_exact entryB readyB pcB
  rw [if_pos self] at retA
  rw [if_pos selfB] at retB
  obtain ⟨f, tailA, exitA, _, _, returnedA, _, _, _, _, _, suffixA⟩ :=
    exit_node_add_exact entryA comparedA.frame retA comparedA.stack comparedA.saved
  obtain ⟨g, tailB, exitB, _, _, returnedB, _, _, _, _, _, suffixB⟩ :=
    exit_node_add_exact entryB comparedB.frame retB comparedB.stack comparedB.saved
  have heads := exactA.trans ((endpoint_phase_public entryA entryB same callA callB).trans exactB.symm)
  have middles := identityA.trans ((identity_phase_public entryA entryB same readyA readyB pcA pcB leafA leafB compareA compareB).trans identityB.symm)
  have stacks : x.regs.get? .x2 = y.regs.get? .x2 := by
    rw [comparedA.stack, comparedB.stack]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  have tails := suffixA.trans ((return_phase_public (a := a) (b := b) (base := base) stacks).trans suffixB.symm)
  rw [doneA.1.completed_trace_eq (runA.append (eqA.append exitA)) doneA.2 returnedA,
    doneB.1.completed_trace_eq (runB.append (eqB.append exitB)) doneB.2 returnedB, heads, middles, tails]

end Discv5.NodeAdd.RISCV64
