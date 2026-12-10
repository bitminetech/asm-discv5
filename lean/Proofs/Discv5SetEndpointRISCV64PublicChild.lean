import Proofs.Discv5SetEndpointRISCV64PublicKeys
import Models.Discv5SetEndpointRISCV64Public

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

theorem first_child_public {p q : Placement} {s t u v : Machine} {base : Address} (v6 : Bool)
    (left : Entry p s base) (right : Entry q t base)
    (frameA : Frame p s u) (frameB : Frame q t v)
    (loansA : FirstLoans s base u v6) (loansB : FirstLoans t base v v6)
    (memA : u.mem = (spillMemory p s 13).mem) (memB : v.mem = (spillMemory q t 13).mem)
    (stateA : u.regs.get? .x10 = some (stateAddress s))
    (stateB : v.regs.get? .x10 = some (stateAddress t))
    (stateEq : stateAddress s = stateAddress t) (endpointEq : endpointAddress s = endpointAddress t)
    (stackEq : Discv5.EntrySet.RISCV64.stackPointer u = Discv5.EntrySet.RISCV64.stackPointer v)
    (linkEq : link u = link v)
    (keys : (Discv5.EntrySet.RISCV64.oldEntries p s).map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.RISCV64.oldEntries q t).map Discv5.EntrySet.Entry.key) :
    Discv5.EntrySet.RISCV64.SamePublic p q u v := by
  refine ⟨linkEq,stackEq,?_,?_,?_,?_,?_⟩
  · simpa [child_state_eq stateA,child_state_eq stateB] using stateEq
  · rw [loansA.1,loansB.1]
  · rw [loansA.2,loansB.2,endpointEq]
  · cases v6 with
    | false => rw [first_input4 left frameA loansA,first_input4 right frameB loansB]
    | true => rw [first_input6 left frameA loansA,first_input6 right frameB loansB]
  · rw [child_old_entries left stateA memA,child_old_entries right stateB memB]
    exact keys

theorem first_child_public_trace {p q : Placement} {s t u v outA outB : Machine} {base : Address}
    {traceA traceB : List Discv5.EntrySet.RISCV64.Access} (v6 : Bool)
    (left : Entry p s base) (right : Entry q t base)
    (frameA : Frame p s u) (frameB : Frame q t v)
    (loansA : FirstLoans s base u v6) (loansB : FirstLoans t base v v6)
    (memA : u.mem = (spillMemory p s 13).mem) (memB : v.mem = (spillMemory q t 13).mem)
    (stateA : u.regs.get? .x10 = some (stateAddress s)) (stateB : v.regs.get? .x10 = some (stateAddress t))
    (stateEq : stateAddress s = stateAddress t) (endpointEq : endpointAddress s = endpointAddress t)
    (stackEq : Discv5.EntrySet.RISCV64.stackPointer u = Discv5.EntrySet.RISCV64.stackPointer v)
    (linkEq : link u = link v)
    (keys : (Discv5.EntrySet.RISCV64.oldEntries p s).map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.RISCV64.oldEntries q t).map Discv5.EntrySet.Entry.key)
    (readyA : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (readyB : Discv5.EntrySet.RISCV64.Entry q v (entrySetPC base))
    (doneA : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u outA traceA)
    (doneB : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) v outB traceB) : traceA = traceB :=
  _root_.RISCV64.discv5_entry_set.equal.publicTrace p q u v (entrySetPC base) outA outB traceA traceB
    readyA readyB (first_child_public v6 left right frameA frameB loansA loansB memA memB
      stateA stateB stateEq endpointEq stackEq linkEq keys) doneA doneB

theorem retained_public_keys {p q : Placement} {s t firstA firstB oldA oldB nextA nextB : Machine}
    {base : Address} (left : Entry p s base) (right : Entry q t base)
    (firstStateA : firstA.regs.get? .x10 = some (stateAddress s))
    (firstStateB : firstB.regs.get? .x10 = some (stateAddress t))
    (nextStateA : nextA.regs.get? .x10 = some (stateAddress s))
    (nextStateB : nextB.regs.get? .x10 = some (stateAddress t))
    (sameA : ∀ a, (table s).Contains a → (view p nextA).byteAt a = (view p oldA).byteAt a)
    (sameB : ∀ a, (table t).Contains a → (view q nextB).byteAt a = (view q oldB).byteAt a)
    (readyA : Discv5.EntrySet.RISCV64.Entry p firstA (entrySetPC base))
    (readyB : Discv5.EntrySet.RISCV64.Entry q firstB (entrySetPC base))
    (resultA : Discv5.EntrySet.RISCV64.Result p firstA oldA)
    (resultB : Discv5.EntrySet.RISCV64.Result q firstB oldB)
    (pub : Discv5.EntrySet.RISCV64.SamePublic p q firstA firstB) :
    (Discv5.EntrySet.RISCV64.oldEntries p nextA).map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.RISCV64.oldEntries q nextB).map Discv5.EntrySet.Entry.key := by
  rw [(retained_table_view left firstStateA nextStateA sameA readyA resultA).2.2.2,
    (retained_table_view right firstStateB nextStateB sameB readyB resultB).2.2.2]
  exact (update_keys _ _ _ _ pub.keys pub.key).2

theorem second_child_public {p q : Placement} {s t u v : Machine} {base : Address} (v6 : Bool)
    (left : Entry p s base) (right : Entry q t base)
    (frameA : Frame p s u) (frameB : Frame q t v)
    (keyA : u.regs.get? .x11 = some (if v6 then base - 3056#64 else base - 3064#64))
    (keyB : v.regs.get? .x11 = some (if v6 then base - 3056#64 else base - 3064#64))
    (sizeA : u.regs.get? .x12 = some (if v6 then 4#64 else 3#64))
    (sizeB : v.regs.get? .x12 = some (if v6 then 4#64 else 3#64))
    (valueA : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueB : v.regs.get? .x13 = some ((localStack t).base + 112#64))
    (widthA : u.regs.get? .x14 = some (portWidth p s))
    (widthB : v.regs.get? .x14 = some (portWidth q t))
    (localEq : (localStack s).base = (localStack t).base) (portEq : port p s = port q t)
    (stackEq : Discv5.EntrySet.RISCV64.stackPointer u = Discv5.EntrySet.RISCV64.stackPointer v)
    (linkEq : link u = link v)
    (stateEq : Discv5.EntrySet.RISCV64.stateAddress u = Discv5.EntrySet.RISCV64.stateAddress v)
    (keys : (Discv5.EntrySet.RISCV64.oldEntries p u).map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.RISCV64.oldEntries q v).map Discv5.EntrySet.Entry.key) :
    Discv5.EntrySet.RISCV64.SamePublic p q u v := by
  refine ⟨linkEq,stackEq,stateEq,?_,?_,?_,keys⟩
  · cases v6 with
    | false => simpa using (second_key keyA sizeA).trans (second_key keyB sizeB).symm
    | true => simpa using (second6_key keyA sizeA).trans (second6_key keyB sizeB).symm
  · rw [second_value valueA widthA,second_value valueB widthB]
    simp [portTemp,portWidth,localEq,portEq]
  · cases v6 with
    | false => rw [second_input_key left frameA keyA sizeA,second_input_key right frameB keyB sizeB]
    | true => rw [second6_input_key left frameA keyA sizeA,second6_input_key right frameB keyB sizeB]

theorem caller_observation_public {s t : Machine} {base : Address} (i : SiteIndex)
    (stack : s.regs.get? .x2 = t.regs.get? .x2)
    (endpoint : s.regs.get? .x18 = t.regs.get? .x18) :
    observe s (sitePC base i) (siteAt i) = observe t (sitePC base i) (siteAt i) := by
  have bases : baseRegister s = baseRegister t := by
    funext r
    cases r with
    | Regidx value =>
      simp only [baseRegister]
      split <;> simp_all
  simp only [observe,bases]

theorem store_child_public {p q : Placement} {s t u v : Machine}
    (pointerA : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (pointerB : v.regs.get? .x10 = some ((localStack t).base + 112#64))
    (widthA : u.regs.get? .x12 = some (portWidth p s))
    (widthB : v.regs.get? .x12 = some (portWidth q t))
    (localEq : (localStack s).base = (localStack t).base) (portEq : port p s = port q t)
    (stackEq : u.regs.get? .x2 = v.regs.get? .x2) (linkEq : link u = link v) :
    Discv5.StoreBE.RISCV64.SamePublic u v := by
  refine ⟨?_,?_,stackEq,linkEq⟩
  · simp [Discv5.StoreBE.RISCV64.pointer,pointerA,pointerB,localEq]
  · simp [Discv5.StoreBE.RISCV64.count,widthA,widthB,portWidth,portEq]

theorem store_child_public_trace {p q : Placement} {s t u v outA outB : Machine} {base : Address}
    {traceA traceB : List Discv5.StoreBE.RISCV64.Access}
    (pointerA : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (pointerB : v.regs.get? .x10 = some ((localStack t).base + 112#64))
    (widthA : u.regs.get? .x12 = some (portWidth p s))
    (widthB : v.regs.get? .x12 = some (portWidth q t))
    (localEq : (localStack s).base = (localStack t).base) (portEq : port p s = port q t)
    (stackEq : u.regs.get? .x2 = v.regs.get? .x2) (linkEq : link u = link v)
    (readyA : Discv5.StoreBE.RISCV64.Entry (storePlacement p) base u)
    (readyB : Discv5.StoreBE.RISCV64.Entry (storePlacement q) base v)
    (sameLayout : storePlacement p = storePlacement q)
    (doneA : Discv5.StoreBE.RISCV64.Call base u outA traceA)
    (doneB : Discv5.StoreBE.RISCV64.Call base v outB traceB) : traceA = traceB := by
  rw [←sameLayout] at readyB
  exact (_root_.RISCV64.discv5_store_be.equal.publicTrace (storePlacement p) base u v outA outB traceA traceB
    readyA readyB (store_child_public pointerA pointerB widthA widthB localEq portEq stackEq linkEq) doneA doneB).1

theorem same_public_return {p q : Placement} {s t u v : Machine} {base : Address} {a b : List Event}
    (left : Entry p s base) (right : Entry q t base) (same : SamePublic p q s t)
    (doneA : Completed p base s u a) (doneB : Completed q base t v b) :
    u.regs.get? .x10 = v.regs.get? .x10 :=
  completed_public_return left right same.family same.port same.keys doneA doneB

end Discv5.SetEndpoint.RISCV64
