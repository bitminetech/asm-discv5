import Proofs.Discv5CandidateInsertX86_64PublicScan

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem copy_child_trace_public {a b : Authority} {s t u v x y : Cpu} {site next : Site}
    {srcA srcB dstA dstB : Address} {width : Nat} {eventsA eventsB : List Discv5.Copy.X86_64.Observation}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (argsA : CopyArgs a s u site next srcA dstA width) (argsB : CopyArgs b t v site next srcB dstB width)
    (source : srcA = srcB) (dest : dstA = dstB) (disp : Address)
    (op : instructionAt site = ⟨.call (.rel disp), 5⟩)
    (targetA : sitePC s.rip site + 5#64 + disp = copyPC s.rip)
    (targetB : sitePC t.rip site + 5#64 + disp = copyPC t.rip)
    (resumeA : sitePC s.rip site + 5#64 = copyResume s next)
    (resumeB : sitePC t.rip site + 5#64 = copyResume t next)
    (runA : Discv5.Copy.X86_64.Completed (enteredCopy s u next) x eventsA)
    (runB : Discv5.Copy.X86_64.Completed (enteredCopy t v next) y eventsB) : eventsA = eventsB := by
  obtain ⟨_, _, spA, linkA⟩ := enter_copy first argsA disp op targetA resumeA
  obtain ⟨_, _, spB, linkB⟩ := enter_copy second argsB disp op targetB resumeB
  have childPublic : Discv5.Copy.X86_64.PublicEq (enteredCopy s u next) (enteredCopy t v next) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change copyPC s.rip = copyPC t.rip
      rw [pub.pc]
    · change u.regs.rdi = v.regs.rdi
      rw [argsA.destination, argsB.destination, dest]
    · change u.regs.rsi = v.regs.rsi
      rw [argsA.source, argsB.source, source]
    · change u.regs.rdx = v.regs.rdx
      rw [argsA.length, argsB.length]
    · rw [spA, spB, public_spill_address pub]
    · change (enteredCopy s u next).mem.readSize .q (enteredCopy s u next).regs.rsp =
        (enteredCopy t v next).mem.readSize .q (enteredCopy t v next).regs.rsp
      rw [spA, spB, linkA, linkB]
      simp [copyResume, pub.pc]
  exact (X86_64.discv5_copy.equal.publicTrace (copyGrants a) (copyGrants b)
    (enteredCopy s u next) (enteredCopy t v next) x y eventsA eventsB
    (checkedCopyEntry first argsA disp op targetA resumeA)
    (checkedCopyEntry second argsB disp op targetB resumeB) childPublic runA runB).1

theorem public_shift_run {a b : Authority} {s t : Cpu} (first : Entry a s) (second : Entry b t)
    (pub : SamePublic s t) (index : Nat) (inside : index < capacity) (next : Nat)
    (bound : next < capacity) (ordered : index ≤ next) {u v : Cpu}
    (readyA : MutableShiftReady s u index next) (readyB : MutableShiftReady t v index next) :
    ∃ x y trace, NativeTrace s.rip (continuation s) u trace x ∧
      NativeTrace t.rip (continuation t) v trace y ∧ ShiftDone s x index ∧ ShiftDone t y index := by
  induction next generalizing u v with
  | zero =>
    have equal : index = 0 := by omega
    obtain ⟨x, runA, cursorA, regsA, memA⟩ := mutableShiftCheck first readyA inside bound
    obtain ⟨y, runB, cursorB, regsB, memB⟩ := mutableShiftCheck second readyB inside bound
    have ca : MutableCursor s 49 x := by simpa [equal] using cursorA
    have cb : MutableCursor t 49 y := by simpa [equal] using cursorB
    have traces : shiftCheckTrace s = shiftCheckTrace t := by simp [shiftCheckTrace, pub.pc]
    refine ⟨x, y, shiftCheckTrace s, NativeTrace.ofReplay runA, ?_, ⟨ca, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨cb, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [traces]; exact NativeTrace.ofReplay runB
    all_goals first | rw [regsA] | rw [regsB]
    all_goals first | exact readyA.stackPtr | exact readyA.scratchReg | exact readyA.lookupReg | exact readyA.nodeReg | exact readyA.indexReg | exact readyB.stackPtr | exact readyB.scratchReg | exact readyB.lookupReg | exact readyB.nodeReg | exact readyB.indexReg
  | succ n ih =>
    by_cases equal : index = n + 1
    · obtain ⟨x, runA, cursorA, regsA, memA⟩ := mutableShiftCheck first readyA inside bound
      obtain ⟨y, runB, cursorB, regsB, memB⟩ := mutableShiftCheck second readyB inside bound
      have ca : MutableCursor s 49 x := by simpa [equal] using cursorA
      have cb : MutableCursor t 49 y := by simpa [equal] using cursorB
      have traces : shiftCheckTrace s = shiftCheckTrace t := by simp [shiftCheckTrace, pub.pc]
      refine ⟨x, y, shiftCheckTrace s, NativeTrace.ofReplay runA, ?_, ⟨ca, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨cb, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [traces]; exact NativeTrace.ofReplay runB
      all_goals first | rw [regsA] | rw [regsB]
      all_goals first | exact readyA.stackPtr | exact readyA.scratchReg | exact readyA.lookupReg | exact readyA.nodeReg | exact readyA.indexReg | exact readyB.stackPtr | exact readyB.scratchReg | exact readyB.lookupReg | exact readyB.nodeReg | exact readyB.indexReg
    · have more : index < n + 1 := by omega
      have positive : 0 < n + 1 := by omega
      obtain ⟨checkA, checkRunA, ca, ra, ma⟩ := mutableShiftCheck first readyA inside bound
      obtain ⟨checkB, checkRunB, cb, rb, mb⟩ := mutableShiftCheck second readyB inside bound
      have ca' : MutableCursor s 42 checkA := by simpa [show ¬ n + 1 ≤ index by omega] using ca
      have cb' : MutableCursor t 42 checkB := by simpa [show ¬ n + 1 ≤ index by omega] using cb
      obtain ⟨argsA, argsRunA, callA, _⟩ := shiftArguments first ca'
        (by rw [ra]; exact readyA.stackPtr) (by rw [ra]; exact readyA.scratchReg)
        (by rw [ra]; exact readyA.lookupReg) (by rw [ra]; exact readyA.nodeReg)
        (by rw [ra]; exact readyA.shiftReg) (by rw [ra]; exact readyA.indexReg) positive bound
      obtain ⟨argsB, argsRunB, callB, _⟩ := shiftArguments second cb'
        (by rw [rb]; exact readyB.stackPtr) (by rw [rb]; exact readyB.scratchReg)
        (by rw [rb]; exact readyB.lookupReg) (by rw [rb]; exact readyB.nodeReg)
        (by rw [rb]; exact readyB.shiftReg) (by rw [rb]; exact readyB.indexReg) positive bound
      obtain ⟨afterA, traceA, copyA, retA, _, _, _, eventsA, shapeA, completeA⟩ := shiftCopy first callA positive bound
      obtain ⟨afterB, traceB, copyB, retB, _, _, _, eventsB, shapeB, completeB⟩ := shiftCopy second callB positive bound
      have slotEq (i : Nat) : slot s i = slot t i := by simp only [slot, pub.lookupAddress]
      have op : instructionAt 47 = ⟨.call (.rel (-11428#64)), 5⟩ := by decide +kernel
      have events := copy_child_trace_public first second pub (shiftCopyArgs first callA positive bound)
        (shiftCopyArgs second callB positive bound) (slotEq _) (slotEq _) (-11428#64) op
        (shift_copy_target s.rip) (shift_copy_target t.rip) (shiftCopyResume s) (shiftCopyResume t) completeA completeB
      have copyEq : traceA = traceB := by rw [shapeA, shapeB, events, pub.pc, public_spill_address pub]
      have backA := retA.cursor.jumpAt (j := 40) first (-33) rfl (by decide)
      have backB := retB.cursor.jumpAt (j := 40) second (-33) rfl (by decide)
      have nextA : MutableShiftReady s (afterA.setRip (sitePC s.rip 40)) index n := by
        refine ⟨backA.2, retA.stackPtr, retA.scratchReg, retA.lookupReg, retA.nodeReg, ?_, retA.indexReg⟩
        simpa using retA.shiftReg
      have nextB : MutableShiftReady t (afterB.setRip (sitePC t.rip 40)) index n := by
        refine ⟨backB.2, retB.stackPtr, retB.scratchReg, retB.lookupReg, retB.nodeReg, ?_, retB.indexReg⟩
        simpa using retB.shiftReg
      obtain ⟨endA, endB, tail, restA, restB, doneA, doneB⟩ := ih (by omega) (by omega) nextA nextB
      refine ⟨endA, endB, _, (((NativeTrace.ofReplay checkRunA).append (NativeTrace.ofReplay argsRunA)).append
        (copyA.append (NativeTrace.ofReplay backA.1))).append restA, ?_, doneA, doneB⟩
      have checks : shiftCheckTrace s = shiftCheckTrace t := by simp [shiftCheckTrace, pub.pc]
      have args : shiftArgumentsTrace s = shiftArgumentsTrace t := by simp [shiftArgumentsTrace, pub.pc]
      rw [checks, args, copyEq, pub.pc]
      exact (((NativeTrace.ofReplay checkRunB).append (NativeTrace.ofReplay argsRunB)).append
        (copyB.append (NativeTrace.ofReplay backB.1))).append restB

theorem public_place_finish {a b : Authority} {s t u v : Cpu} {index : Nat}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t) (inside : index < capacity)
    (doneA : ShiftDone s u index) (doneB : ShiftDone t v index) :
    ∃ x y trace, NativeTrace s.rip (continuation s) u trace x ∧
      NativeTrace t.rip (continuation t) v trace y ∧ x.rip = continuation s ∧ y.rip = continuation t := by
  obtain ⟨argsA, argsRunA, callA, _⟩ := placeArguments first doneA inside
  obtain ⟨argsB, argsRunB, callB, _⟩ := placeArguments second doneB inside
  obtain ⟨placedA, traceA, copyA, retA, _, _, _, eventsA, shapeA, completeA⟩ := placeCopy first callA inside
  obtain ⟨placedB, traceB, copyB, retB, _, _, _, eventsB, shapeB, completeB⟩ := placeCopy second callB inside
  have slotEq : slot s index = slot t index := by simp only [slot, pub.lookupAddress]
  have op : instructionAt 54 = ⟨.call (.rel (-11455#64)), 5⟩ := by decide +kernel
  have events := copy_child_trace_public first second pub (placeCopyArgs first callA inside)
    (placeCopyArgs second callB inside) pub.nodeAddress slotEq (-11455#64) op
    (place_copy_target s.rip) (place_copy_target t.rip) (placeCopyResume s) (placeCopyResume t) completeA completeB
  have copyEq : traceA = traceB := by rw [shapeA, shapeB, events, pub.pc, public_spill_address pub]
  let clearA := writeWord placedA (slot s index + 104#64) 0 (sitePC s.rip 56)
  let clearB := writeWord placedB (slot t index + 104#64) 0 (sitePC t.rip 56)
  have clearedA := clearMetadata first retA inside
  have clearedB := clearMetadata second retB inside
  obtain ⟨countA, countRunA, readyA, _⟩ := prepareCount first clearedA.2 retA.stackPtr retA.scratchReg retA.lookupReg
  obtain ⟨countB, countRunB, readyB, _⟩ := prepareCount second clearedB.2 retB.stackPtr retB.scratchReg retB.lookupReg
  have storedA := storeCount first readyA
  have storedB := storeCount second readyB
  have p62A := storedA.2.immAt (j := 63) first .rax 1 5 rfl (by decide)
  have p62B := storedB.2.immAt (j := 63) second .rax 1 5 rfl (by decide)
  have p63A := p62A.2.jumpAt (j := 65) first 2 rfl (by decide)
  have p63B := p62B.2.jumpAt (j := 65) second 2 rfl (by decide)
  obtain ⟨endA, finishA, abiA, _, _, _, _⟩ := mutableFinish first p63A.2 readyA.stackPtr
  obtain ⟨endB, finishB, abiB, _, _, _, _⟩ := mutableFinish second p63B.2 readyB.stackPtr
  refine ⟨endA, endB, _, (NativeTrace.ofReplay argsRunA).append (copyA.append
    ((NativeTrace.ofReplay clearedA.1).append ((NativeTrace.ofReplay countRunA).append
    ((NativeTrace.ofReplay storedA.1).append ((NativeTrace.ofReplay p62A.1).append
      ((NativeTrace.ofReplay p63A.1).append (NativeTrace.ofReplay finishA))))))), ?_, abiA.1, abiB.1⟩
  have arguments : placeArgumentsTrace s = placeArgumentsTrace t := by simp [placeArgumentsTrace, pub.pc]
  have counts : countTrace s = countTrace t := by simp [countTrace, countAddress, pub.pc, pub.lookupAddress]
  have finish : finishTrace s = finishTrace t := by
    simp [finishTrace, pub.pc, pub.stack, public_pop pub]
  rw [arguments, copyEq, pub.pc, slotEq, counts, show countAddress s = countAddress t by simp [countAddress, pub.lookupAddress], finish]
  exact (NativeTrace.ofReplay argsRunB).append (copyB.append
    ((NativeTrace.ofReplay clearedB.1).append ((NativeTrace.ofReplay countRunB).append
    ((NativeTrace.ofReplay storedB.1).append ((NativeTrace.ofReplay p62B.1).append
      ((NativeTrace.ofReplay p63B.1).append (NativeTrace.ofReplay finishB)))))))

theorem accepted_public_trace {a b : Authority} {s t u v : Cpu} {x y : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (different : identifier s.mem (localId s) ≠ identifier s.mem (node s))
    (absent : candidateResult s = 0#64) (inside : insertionIndex s < capacity)
    (runA : NativeTrace s.rip (continuation s) s x u) (doneA : u.rip = continuation s)
    (runB : NativeTrace t.rip (continuation t) t y v) (doneB : v.rip = continuation t) : x = y := by
  have countBound : insertionIndex s ≤ count s := by
    have h := position_bound (identifier s.mem (lookup s)) (readNode s.mem (node s)) (active s s)
    simpa [insertionIndex, active, count] using h
  have ordered : insertionIndex s ≤ lastSlot s := by
    unfold lastSlot
    apply Nat.le_min.mpr
    constructor
    · exact countBound
    · change insertionIndex s < 16 at inside
      change insertionIndex s ≤ 15
      omega
  have bound : lastSlot s < capacity := by
    unfold lastSlot
    have h := Nat.min_le_right (count s) (capacity - 1)
    unfold capacity Discv5.Reference.CandidateFind.capacity at *
    omega
  have lastEq : lastSlot s = lastSlot t := by simp [lastSlot, pub.countEq]
  obtain ⟨scanA, scanB, prefixTrace, pathA, pathB, stateA, stateB⟩ :=
    public_scan_from_entry first second pub different absent
  have limit : insertionIndex s ≤ capacity := position_limit first
  obtain ⟨guardedA, guardA, edgeA⟩ := capacityGuard first stateA limit
  obtain ⟨guardedB, guardB, edgeB⟩ := capacityGuard second stateB limit
  rw [if_pos inside] at edgeA edgeB
  obtain ⟨shiftA, setupA, readyA⟩ := shiftSetup first edgeA
  obtain ⟨shiftB, setupB, readyB⟩ := shiftSetup second edgeB
  have mutableB : MutableShiftReady t shiftB (insertionIndex s) (lastSlot s) := by
    rw [lastEq]; exact readyB.mutable
  obtain ⟨afterA, afterB, shiftTrace, shiftRunA, shiftRunB, shiftedA, shiftedB⟩ :=
    public_shift_run first second pub (insertionIndex s) inside (lastSlot s) bound ordered readyA.mutable mutableB
  obtain ⟨endA, endB, tail, finishA, finishB, retA, retB⟩ :=
    public_place_finish first second pub inside shiftedA shiftedB
  have guardEq : capacityTrace s = capacityTrace t := by simp [capacityTrace, pub.pc]
  have setupEq : shiftSetupTrace s = shiftSetupTrace t := by simp [shiftSetupTrace, pub.pc, pub.countEq]
  have allA := pathA.append ((NativeTrace.ofReplay guardA).append ((NativeTrace.ofReplay setupA).append (shiftRunA.append finishA)))
  have allB := pathB.append ((NativeTrace.ofReplay guardB).append ((NativeTrace.ofReplay setupB).append (shiftRunB.append finishB)))
  obtain ⟨_, eqA⟩ := runA.unique allA doneA retA
  obtain ⟨_, eqB⟩ := runB.unique allB doneB retB
  rw [eqA, eqB, guardEq, setupEq]

theorem universal_public_trace {a b : Authority} {s t u v : Cpu} {x y : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (runA : NativeTrace s.rip (continuation s) s x u) (doneA : u.rip = continuation s)
    (runB : NativeTrace t.rip (continuation t) t y v) (doneB : v.rip = continuation t) : x = y := by
  by_cases same : identifier s.mem (localId s) = identifier s.mem (node s)
  · exact local_public_trace first second pub same runA doneA runB doneB
  · by_cases present : candidateResult s ≠ 0#64
    · exact duplicate_public_trace first second pub same present runA doneA runB doneB
    · have absent : candidateResult s = 0#64 := by simpa using present
      by_cases inside : insertionIndex s < capacity
      · exact accepted_public_trace first second pub same absent inside runA doneA runB doneB
      · exact full_public_trace first second pub same absent (by omega) runA doneA runB doneB

#print axioms Discv5.CandidateInsert.X86_64.universal_public_trace
#print axioms Discv5.CandidateInsert.X86_64.accepted_public_trace
#print axioms Discv5.CandidateInsert.X86_64.public_place_finish
#print axioms Discv5.CandidateInsert.X86_64.public_shift_run
#print axioms Discv5.CandidateInsert.X86_64.copy_child_trace_public
end Discv5.CandidateInsert.X86_64
