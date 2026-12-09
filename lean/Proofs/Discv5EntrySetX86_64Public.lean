import Proofs.Discv5EntrySetX86_64Bound

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem scan_congr (key : List UInt8) (a b : List Discv5.EntrySet.Entry)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) :
    scan key a = scan key b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [scan]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [scan, same.1, ih ys same.2]

theorem same_public_outcome {s u : Cpu} (samePublic : SamePublic s u) :
    count s = count u ∧ selected s = selected u ∧
      (scan (input s).key (oldEntries s)).2 = (scan (input u).key (oldEntries u)).2 ∧
      decideUpdate (oldEntries s) (input s).key = decideUpdate (oldEntries u) (input u).key := by
  obtain ⟨_, _, _, _, _, _, key, keys⟩ := samePublic
  have occupancy : count s = count u := by
    have n := congrArg List.length keys
    simpa only [List.length_map, show (oldEntries s).length = count s from entries_count _ _ _,
      show (oldEntries u).length = count u from entries_count _ _ _] using n
  have step : scan (input s).key (oldEntries s) = scan (input u).key (oldEntries u) := by
    rw [key]
    exact scan_congr _ _ _ keys
  have selectedEq : selected s = selected u := congrArg Prod.fst step
  have matchedEq := congrArg Prod.snd step
  exact ⟨occupancy, selectedEq, matchedEq, by rw [outcome_native, outcome_native, matchedEq, selectedEq, occupancy]⟩

theorem same_public_trace {s u : Cpu} (samePublic : SamePublic s u) : executionEvents s = executionEvents u := by
  obtain ⟨occupancy, index, matched, outcome⟩ := same_public_outcome samePublic
  have indices : (scan (input s).key (oldEntries s)).1 = (scan (input u).key (oldEntries u)).1 := index
  obtain ⟨pc, sp, _, base, keyLoanEq, valueLoanEq, key, keys⟩ := samePublic
  have frameEq : frame s = frame u := by simp [frame,sp]
  have stackEq : stack s = stack u := by simp [stack,sp]
  have countEq : countAddress s = countAddress u := by simp [countAddress,base]
  have addressEq (i : Nat) : slotAddress s i = slotAddress u i := by simp [slotAddress,entriesAddress,base]
  have keySize : keyLength s = keyLength u := congrArg Region.size keyLoanEq
  have valueSize : valueLength s = valueLength u := congrArg Region.size valueLoanEq
  have keyTrace (a b : Address) (x y : List UInt8) (i n : Nat) :
      keyRetirement s.rip a b x y i n = keyRetirement u.rip a b x y i n := by
    rw [pc]
  have scanTrace (k : List UInt8) (a b : List Discv5.EntrySet.Entry)
      (equal : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) (i : Nat) :
      scanRetirement s k i a = scanRetirement u k i b := by
    induction a generalizing b i with
    | nil => cases b <;> simp_all [scanRetirement]
    | cons x xs ih =>
      cases b with
      | nil => simp at equal
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at equal
        simp only [scanRetirement,pc,frameEq,addressEq,keyLoanEq,equal.1,keyTrace,ih ys equal.2]
  have shiftTrace (top n : Nat) : shiftEvents s top n = shiftEvents u top n := by
    induction n generalizing top with
    | zero => simp [shiftEvents,shiftGateEvents,pc,frameEq]
    | succ n ih => simp [shiftEvents,shiftNextEvents,shiftGateEvents,shiftCopyEvents,pc,frameEq,stackEq,addressEq,ih]
  have saved : saveTrace s 6 = saveTrace u 6 := by simp [saveTrace,saveAddress,pc,sp]
  have restored (n : Nat) : restoreTrace s n = restoreTrace u n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [restoreTrace,restoreEvent,restoreAddress,ih,pc,sp]
  have search : entrySearchEvents s = entrySearchEvents u := by
    simp only [entrySearchEvents,prologueEvents,searchEvents,saved,pc,sp,frameEq,countEq,key,
      scanTrace _ _ _ keys]
  unfold executionEvents
  rw [matched,occupancy]
  split
  · simp [replaceEvents,search,installEvents,installPrefixEvents,leafPayloadEvents,
      inputRegion,keyLoanEq,valueLoanEq,keySize,valueSize,pc,sp,frameEq,stackEq,addressEq,index,
      finishTrace,restored]
  · split
    · simp [insertionEvents,reserveEvents,countEvents,search,installEvents,installPrefixEvents,leafPayloadEvents,
        inputRegion,keyLoanEq,valueLoanEq,keySize,valueSize,pc,sp,frameEq,stackEq,addressEq,index,occupancy,
        shiftTrace,countEq,finishTrace,restored]
    · simp [fullEvents,search,pc,sp,frameEq,indices,occupancy,finishTrace,restored]

theorem public_trace {g h : Grants} {s u t v : Cpu} {events other : List Event}
    (first : Entry g s) (second : Entry h u) (same : SamePublic s u)
    (left : Completed s t events) (right : Completed u v other) : events = other := by
  rw [every_run_trace first left,every_run_trace second right]
  exact same_public_trace same

theorem disclosure {g h : Grants} {s u t v : Cpu} {events other : List Event}
    (first : Entry g s) (second : Entry h u) (same : SamePublic s u)
    (left : Completed s t events) (right : Completed u v other) :
    events = other ∧ t.regs.rax = v.regs.rax ∧
      ∀ a, ¬(stack s).Contains a → ¬(table s).Contains a →
        t.mem.read a = s.mem.read a ∧ v.mem.read a = u.mem.read a := by
  have stackEq : stack s = stack u := by simp [stack,same.2.1]
  have tableEq : table s = table u := by simp [table,countAddress,same.2.2.2.1]
  refine ⟨public_trace first second same left right,?_,?_⟩
  · rw [every_run_status first left,every_run_status second right,(same_public_outcome same).2.2.2]
  · intro a hs ht
    exact ⟨(every_run_frame first left).exterior a hs ht,
      (every_run_frame second right).exterior a (stackEq ▸ hs) (tableEq ▸ ht)⟩

theorem public_timing {g h : Grants} {s u t v : Cpu} {events other : List Event}
    (first : Entry g s) (second : Entry h u) (same : SamePublic s u)
    (left : Completed s t events) (right : Completed u v other) (cost : Event → Nat) :
    (events.map cost).sum = (other.map cost).sum := by
  rw [public_trace first second same left right]

end Discv5.EntrySet.X86_64
