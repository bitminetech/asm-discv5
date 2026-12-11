import Proofs.Discv5NodeAddRISCV64PublicRoute
import Proofs.Discv5NodeAddRISCV64WriteReturn

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem tail_writes_public {p q : Placement} {a b : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} (same : PublicEq p q a b left right) (i : Nat) :
    tailWritesTrace p a base i = tailWritesTrace q b base i := by
  unfold tailWritesTrace
  rw [public_slot_address same, same.enrAddress, same.recordAddress, same.payloadAddress, same.payloadLength]
  have endpoints : (endpointBuffer a).base = (endpointBuffer b).base := by
    change stackPointer a - 144#64 + 112#64 = stackPointer b - 144#64 + 112#64
    rw [same.sp]
  rw [endpoints]

theorem slot_return_public {a b u v : Machine} {base slotA slotB : Address}
    (stack : u.regs.get? .x2 = v.regs.get? .x2) : slotReturnTrace a u base slotA = slotReturnTrace b v base slotB := by
  unfold slotReturnTrace
  congr 1
  apply return_phase_public
  rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
    register_other _ _ _ _ _ _ (by decide) (by decide) (by decide), stack]

theorem refresh_writes_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {i : Nat}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (fit : i < 442) (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 248#64)) (pcB : v.regs.get? .PC = some (base + 248#64))
    (slotA : u.regs.get? .x19 = some (slotAddress (tableView p a) i))
    (slotB : v.regs.get? .x19 = some (slotAddress (tableView q b) i)) :
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      x.regs.get? .PC = some (continuation a) ∧ y.regs.get? .PC = some (continuation b) := by
  obtain ⟨x, traceA, runA, _, _, exitA, _, _, _, _, _, _, _, postA, stackA, exactA⟩ :=
    refresh_write_return entryA readyA fit pcA slotA
  obtain ⟨y, traceB, runB, _, _, exitB, _, _, _, _, _, _, _, postB, stackB, exactB⟩ :=
    refresh_write_return entryB readyB fit pcB slotB
  have stacks : postA.regs.get? .x2 = postB.regs.get? .x2 := by
    rw [stackA, stackB]
    change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
    rw [same.sp]
  have traces : traceA = traceB := by
    rw [exactA, exactB, tail_writes_public same i, slot_return_public stacks]
  refine ⟨x,y,traceA,runA,?_,exitA,exitB⟩
  rw [traces]
  exact runB

theorem completed_known_slot_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {trace ea eb : List Access} {i : Nat}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (acceptA : (EndpointResult p a).1 ≠ 0) (platformA : FitsPlatform p a base) (platformB : FitsPlatform q b base)
    (runA : AfterPublicSearch p a u base left trace) (runB : AfterPublicSearch q b v base right trace)
    (selected : selectedSlot p a left = some i) (doneA : Completed base a ta ea) (doneB : Completed base b tb eb) :
    ea = eb := by
  by_cases advances : ((tableView p a).slots i).sequence.toNat < left.seq.toNat
  · obtain ⟨x,y,pre,firstA,firstB,guardA,guardB,pcA,pcB,slotA,slotB⟩ :=
      known_sequence_public entryA entryB same runA runB selected
    rw [if_pos advances] at pcA pcB
    have row := selected_slot_bound selected
    obtain ⟨m,n,filter,filterA,filterB,readyA,readyB,nextA,nextB,oldA,oldB⟩ :=
      known_fits_public entryA entryB same acceptA row guardA guardB pcA pcB slotA slotB platformA platformB
    let permit := fits (tableView p a) (EndpointResult p a).2 (((tableView p a).slots i).bucket.zeroExtend 64)
      (slotAddress (tableView p a) i)
    change m.regs.get? .PC = some (if permit then base + 248#64 else base + 324#64) at nextA
    change n.regs.get? .PC = some (if permit then base + 248#64 else base + 324#64) at nextB
    cases decision : permit
    · simp only [decision, Bool.false_eq_true, if_false] at nextA nextB
      obtain ⟨f, tailA, exitA, _, _, returnedA, _, _, _, _, _, suffixA⟩ :=
        exit_node_add_exact entryA readyA.frame nextA readyA.stack readyA.saved
      obtain ⟨g, tailB, exitB, _, _, returnedB, _, _, _, _, _, suffixB⟩ :=
        exit_node_add_exact entryB readyB.frame nextB readyB.stack readyB.saved
      have stacks : m.regs.get? .x2 = n.regs.get? .x2 := by
        rw [readyA.stack, readyB.stack]
        change some (stackPointer a - 144#64) = some (stackPointer b - 144#64)
        rw [same.sp]
      have tails := suffixA.trans ((return_phase_public (a := a) (b := b) (base := base) stacks).trans suffixB.symm)
      rw [doneA.1.completed_trace_eq (firstA.append (filterA.append exitA)) doneA.2 returnedA,
        doneB.1.completed_trace_eq (firstB.append (filterB.append exitB)) doneB.2 returnedB, tails]
    · simp only [decision, if_true] at nextA nextB
      obtain ⟨f,g,tail,writeA,writeB,returnedA,returnedB⟩ :=
        refresh_writes_public entryA entryB same row readyA readyB nextA nextB oldA oldB
      rw [doneA.1.completed_trace_eq (firstA.append (filterA.append writeA)) doneA.2 returnedA,
        doneB.1.completed_trace_eq (firstB.append (filterB.append writeB)) doneB.2 returnedB]
  · exact stale_sequence_public entryA entryB same runA runB selected (Nat.le_of_not_lt advances) doneA doneB

end Discv5.NodeAdd.RISCV64
