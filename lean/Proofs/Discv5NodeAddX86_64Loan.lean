import Proofs.Discv5NodeAddX86_64BitScanFrame
import Models.Discv5NodeAddX86_64Contract

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192

/-- A child instruction cannot overwrite the link pushed by the wrapper.
Parent instructions use a separate link check when they execute CALL. -/
def FrameWritable (s : Cpu) (event : Access) (a : Val) : Prop :=
  (callerCode s).Contains event.pc ∨ ¬(stackSlice s 96 8).Contains a

private theorem output_outside_link {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {r : Region} (output : r ∈ [tableLoan s, refreshLoan s]) {a : Val} (inside : r.Contains a) :
    ¬(stackSlice s 96 8).Contains a := by
  have slot := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  exact fun overlap => entry.portableSeparate _ output (stack s) (by simp) a inside (slot.2 a overlap)

/-- Every fetched byte and observed data byte lies in a declared loan and
has the caller's corresponding permission. -/
def EventGranted (g : Grants) (s : Cpu) (event : Access) : Prop :=
  (∃ code ∈ codeRegions s, ∀ j < event.length,
    code.Contains (event.pc + BitVec.ofNat 64 j) ∧ g.exec (event.pc + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.read = some (a,n) → ∀ j < n, ∃ loan ∈ readRegions s,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.read (a + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.write = some (a,n) → ∃ loan ∈ writeRegions s, ∀ j < n,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.write (a + BitVec.ofNat 64 j) ∧
    FrameWritable s event (a + BitVec.ofNat 64 j))

def AllGranted (g : Grants) (s : Cpu) (events : List Access) : Prop :=
  ∀ event ∈ events, EventGranted g s event

theorem AllGranted.append {g : Grants} {s : Cpu} {xs ys : List Access}
    (left : AllGranted g s xs) (right : AllGranted g s ys) : AllGranted g s (xs ++ ys) := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact left event member
  · exact right event member

theorem prologue_event_granted {g : Grants} {s : Cpu} (entry : Entry g s enr) {n : Nat} (fit : n < 6) :
    EventGranted g s (prologueEvent s n) := by
  have member : callerCode s ∈ codeRegions s := by simp [codeRegions]
  have writable : stack s ∈ writeRegions s := by simp [writeRegions]
  refine ⟨⟨callerCode s, member, ?_⟩, ?_, ?_⟩
  · intro j hj
    have inside : (callerCode s).Contains ((prologueEvent s n).pc + BitVec.ofNat 64 j) := by
      have bound : offsets[n]! + j < Image.x86_64.length := by
        have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        have max : offsets[n]! + 2 ≤ Image.x86_64.length := by
          rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
        have size : j < 2 := by simp [prologueEvent] at hj; split at hj <;> omega
        omega
      have hit := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) bound
      simpa [callerCode, prologueEvent, BitVec.ofNat_add, BitVec.add_assoc] using hit
    exact ⟨inside, (entry.codeGrant _ member _ inside).1⟩
  · intro a width read
    simp [prologueEvent] at read
  · intro a width write
    simp only [prologueEvent, Option.some.injEq, Prod.mk.injEq] at write
    obtain ⟨rfl, rfl⟩ := write.symm
    refine ⟨stack s, writable, ?_⟩
    intro j hj
    have inside := slot_inside entry (n := n+1) (by omega) (by omega) hj
    refine ⟨inside, (entry.writeGrant _ writable _ inside).1, Or.inl ?_⟩
    have static : ∀ site : Fin 6, offsets[site.val]! < Image.x86_64.length := by decide +kernel
    exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (static ⟨n, fit⟩)

theorem prologue_granted {g : Grants} {s : Cpu} (entry : Entry g s enr) {n : Nat} (fit : n ≤ 6) :
    AllGranted g s (prologueTrace s n) := by
  induction n with
  | zero => simp [AllGranted, prologueTrace]
  | succ n ih =>
    apply AllGranted.append (ih (by omega))
    intro event member
    simp only [List.mem_singleton] at member
    subst event
    exact prologue_event_granted entry (by omega)

def RegionCovered (r : Region) (parents : List Region) : Prop :=
  ∃ parent ∈ parents, ∀ a, r.Contains a → parent.Contains a

def CopyLoansCovered (initial child : Cpu) : Prop :=
  RegionCovered (Discv5.Copy.X86_64.code child) (codeRegions initial) ∧
  RegionCovered (Discv5.Copy.X86_64.source child) (readRegions initial) ∧
  RegionCovered (Discv5.Copy.X86_64.stack child) (readRegions initial) ∧
  RegionCovered (Discv5.Copy.X86_64.destination child) [tableLoan initial, refreshLoan initial]

theorem copy_event_granted {g : Grants} {initial child : Cpu} {event : Discv5.Copy.X86_64.Observation}
    (entry : Entry g initial enr) (scope : CopyLoansCovered initial child)
    (granted : Discv5.Copy.X86_64.Granted (copyAuthority g) child event) :
    EventGranted g initial (copyAccess event) := by
  obtain ⟨code, codeMember, codeSubset⟩ := scope.1
  obtain ⟨source, sourceMember, sourceSubset⟩ := scope.2.1
  obtain ⟨stack, stackMember, stackSubset⟩ := scope.2.2.1
  obtain ⟨dest, destMember, destSubset⟩ := scope.2.2.2
  refine ⟨⟨code, codeMember, ?_⟩, ?_, ?_⟩
  · intro j bound
    obtain ⟨inside, permit⟩ := granted.1 j bound
    exact ⟨codeSubset _ inside, permit⟩
  · intro a n read j bound
    have childRead : event.read = some (a,n) := read
    obtain ⟨inside, permit⟩ := granted.2.1 a n childRead j bound
    rcases inside with src | stk
    · exact ⟨source, sourceMember, sourceSubset _ src, permit⟩
    · exact ⟨stack, stackMember, stackSubset _ stk, permit⟩
  · intro a n write
    cases h : event.write with
    | none => simp [copyAccess, h] at write
    | some p =>
      have eq : (p,1) = (a,n) := by simpa [copyAccess, h] using write
      cases eq
      obtain ⟨inside, permit⟩ := granted.2.2 a h
      refine ⟨dest, by simpa only [writeRegions, List.mem_cons] using Or.inr destMember, ?_⟩
      intro j bound
      have zero : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (destSubset a inside) (And.intro permit (Or.inr (output_outside_link entry destMember (destSubset a inside))))

theorem copy_trace_granted {g : Grants} {initial child final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g initial enr)
    (childEntry : Discv5.Copy.X86_64.Entry (copyAuthority g) child)
    (atChild : child.rip = childPC initial.rip .copy)
    (scope : CopyLoansCovered initial child)
    (complete : Discv5.Copy.X86_64.Completed child final trace) :
    Replay initial.rip (continuation initial) child (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) := by
  have run := complete.1
  rw [atChild] at run
  refine ⟨inline_copy_exact entry run, ?_⟩
  intro event member
  obtain ⟨childEvent, childMember, rfl⟩ := List.mem_map.mp member
  exact copy_event_granted entry scope ((X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ childEntry complete).1 childEvent childMember)

theorem copy1_loans_covered {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final) :
    CopyLoansCovered initial (copy1Call initial ready final) := by
  have regs := copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by simp [enrInput])
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0 + 32 ≤ 448; omega)
  have ce : Discv5.Copy.X86_64.code (copy1Call initial ready final) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy1Call initial ready final) = ⟨enrBase initial,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy1Call initial ready final) = ⟨ready.regs.r12,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy1Call initial ready final) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  refine ⟨⟨childCode initial .copy, codeMember, ?_⟩, ⟨enrInput initial, enrMember, ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨tableLoan initial, by simp, ?_⟩⟩
  · intro p hit; simpa [ce] using hit
  · intro p hit
    rw [se] at hit
    exact sourcePart.2 p (by simpa [enrInput] using hit)
  · intro p hit
    rw [re] at hit
    exact returnPart.2 p hit
  · intro p hit
    rw [de] at hit
    exact slot.2 p (destPart.2 p (by simpa using hit))

theorem copy2_loans_covered {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    CopyLoansCovered initial (copy2Call initial out) := by
  have regs := copy2_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 32 33 (by omega) (by simp [enrInput])
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 32 33 (by omega) (by change 32 + 33 ≤ 448; omega)
  have ce : Discv5.Copy.X86_64.code (copy2Call initial out) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy2Call initial out) = ⟨enrBase initial + 32#64,33⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy2Call initial out) = ⟨ready.regs.r12 + 32#64,33⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy2Call initial out) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  refine ⟨⟨childCode initial .copy, codeMember, ?_⟩, ⟨enrInput initial, enrMember, ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨tableLoan initial, by simp, ?_⟩⟩
  · intro p hit; simpa [ce] using hit
  · intro p hit
    rw [se] at hit
    exact sourcePart.2 p (by simpa [enrInput] using hit)
  · intro p hit
    rw [re] at hit
    exact returnPart.2 p hit
  · intro p hit
    rw [de] at hit
    exact slot.2 p (destPart.2 p (by simpa using hit))

theorem copy3_loans_covered {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    CopyLoansCovered initial (copy3Call initial out) := by
  have regs := copy3_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 72 32 (by omega) (by change 72 + 32 ≤ 448; omega)
  have ce : Discv5.Copy.X86_64.code (copy3Call initial out) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy3Call initial out) = ⟨initial.regs.rsp - 88#64,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy3Call initial out) = ⟨ready.regs.r12 + 72#64,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy3Call initial out) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  refine ⟨⟨childCode initial .copy, codeMember, ?_⟩, ⟨stack initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨tableLoan initial, by simp, ?_⟩⟩
  · intro p hit; simpa [ce] using hit
  · intro p hit
    rw [se] at hit
    exact sourcePart.2 p (by simpa [stackSlice] using hit)
  · intro p hit
    rw [re] at hit
    exact returnPart.2 p hit
  · intro p hit
    rw [de] at hit
    exact slot.2 p (destPart.2 p (by simpa using hit))

theorem copy4_loans_covered {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) (record : out.regs.rbp = recordBase initial) :
    CopyLoansCovered initial (copy4Call initial ready out) := by
  have regs := copy4_registers entry zeroFacts facts record
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 144 (recordLength initial) (entry.recordBound.1) (by change 144 + recordLength initial ≤ 448; have h := entry.recordBound; omega)
  have ce : Discv5.Copy.X86_64.code (copy4Call initial ready out) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy4Call initial ready out) = recordPayload initial := by
    simp [Discv5.Copy.X86_64.source, recordPayload, recordLength, regs]
  have de : Discv5.Copy.X86_64.destination (copy4Call initial ready out) = ⟨ready.regs.r12 + 144#64,recordLength initial⟩ := by
    simp [Discv5.Copy.X86_64.destination, recordLength, regs]
  have re : Discv5.Copy.X86_64.stack (copy4Call initial ready out) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  refine ⟨⟨childCode initial .copy, codeMember, ?_⟩, ⟨recordPayload initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨tableLoan initial, by simp, ?_⟩⟩
  · intro p hit; simpa [ce] using hit
  · intro p hit
    rw [se] at hit
    exact hit
  · intro p hit
    rw [re] at hit
    exact returnPart.2 p hit
  · intro p hit
    rw [de] at hit
    exact slot.2 p (destPart.2 p (by simpa using hit))

theorem copy1_actual_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready prior)
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready prior) final trace) :
    Replay initial.rip (continuation initial) (copy1Call initial ready prior) (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) :=
  copy_trace_granted entry (copy1_entry entry zeroFacts facts) (copy1_registers facts).2.2.2.2.1
    (copy1_loans_covered entry zeroFacts facts) complete

theorem copy2_actual_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial prior) final trace) :
    Replay initial.rip (continuation initial) (copy2Call initial prior) (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) :=
  copy_trace_granted entry (copy2_entry entry zeroFacts facts) (copy2_registers facts).2.2.2.2.1
    (copy2_loans_covered entry zeroFacts facts) complete

theorem copy3_actual_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial prior) final trace) :
    Replay initial.rip (continuation initial) (copy3Call initial prior) (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) :=
  copy_trace_granted entry (copy3_entry entry zeroFacts facts) (copy3_registers facts).2.2.2.2.1
    (copy3_loans_covered entry zeroFacts facts) complete

theorem copy4_actual_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (record : prior.regs.rbp = recordBase initial)
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready prior) final trace) :
    Replay initial.rip (continuation initial) (copy4Call initial ready prior) (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) :=
  copy_trace_granted entry (copy4_entry entry zeroFacts facts record) (copy4_registers entry zeroFacts facts record).2.2.2.2.1
    (copy4_loans_covered entry zeroFacts facts record) complete

theorem refresh_copy1_loans_covered {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final) :
    CopyLoansCovered initial (refreshCopy1Call initial ready final) := by
  have regs := refresh_copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by simp [enrInput])
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0 + 32 ≤ 448; omega)
  have ce : Discv5.Copy.X86_64.code (refreshCopy1Call initial ready final) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (refreshCopy1Call initial ready final) = ⟨enrBase initial,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final) = ⟨ready.regs.r12,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (refreshCopy1Call initial ready final) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  refine ⟨⟨childCode initial .copy, codeMember, ?_⟩, ⟨enrInput initial, enrMember, ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨tableLoan initial, by simp, ?_⟩⟩
  · intro p hit; simpa [ce] using hit
  · intro p hit
    rw [se] at hit
    exact sourcePart.2 p (by simpa [enrInput] using hit)
  · intro p hit
    rw [re] at hit
    exact returnPart.2 p hit
  · intro p hit
    rw [de] at hit
    exact slot.2 p (destPart.2 p (by simpa using hit))

theorem refresh_copy1_actual_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready prior)
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready prior) final trace) :
    Replay initial.rip (continuation initial) (refreshCopy1Call initial ready prior) (trace.map copyAccess) final ∧
      AllGranted g initial (trace.map copyAccess) :=
  copy_trace_granted entry (refresh_copy1_entry entry zeroFacts facts) (refresh_copy1_registers facts).2.2.2.2.1
    (refresh_copy1_loans_covered entry zeroFacts facts) complete

theorem endpoint_event_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {event : Discv5.ENREndpoint.X86_64.Observation}
    (granted : Discv5.ENREndpoint.X86_64.Granted (endpointGrants g) (endpointCallState initial) event) :
    EventGranted g initial (endpointAccess event) := by
  have codeMember : childCode initial .endpoint ∈ codeRegions initial := by simp [codeRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have stackRead : stack initial ∈ readRegions initial := by simp [readRegions]
  have stackWrite : stack initial ∈ writeRegions initial := by simp [writeRegions]
  have outputPart := stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have regions := endpoint_regions initial
  refine ⟨⟨childCode initial .endpoint, codeMember, ?_⟩, ?_, ?_⟩
  · intro j bound
    obtain ⟨inside, canonical, permit⟩ := granted.1 j bound
    rw [regions.1] at inside
    exact ⟨inside, permit⟩
  · intro a n read j bound
    have childRead : event.read = some (a,n) := read
    obtain ⟨inside, canonical, permit⟩ := granted.2.1 a n childRead j bound
    rcases inside with input | stk
    · rw [regions.2.1] at input
      exact ⟨enrInput initial, enrMember, endpoint_input_subset entry _ input, permit⟩
    · rw [regions.2.2.2] at stk
      exact ⟨stack initial, stackRead, returnPart.2 _ stk, permit⟩
  · intro a n write
    have childWrite : event.write = some (a,n) := write
    refine ⟨stack initial, stackWrite, ?_⟩
    intro j bound
    obtain ⟨inside, canonical, permit⟩ := granted.2.2 a n childWrite j bound
    rw [regions.2.2.1] at inside
    exact ⟨outputPart.2 _ inside, permit, Or.inr (fun overlap =>
      stack_slices_disjoint entry _ overlap inside)⟩

theorem endpoint_actual_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∃ final, Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) final ∧
      Replay initial.rip (continuation initial) (endpointCallState initial)
        ((Discv5.ENREndpoint.X86_64.fullTrace (endpointCallState initial)).map endpointAccess) final ∧
      AllGranted g initial ((Discv5.ENREndpoint.X86_64.fullTrace (endpointCallState initial)).map endpointAccess) := by
  obtain ⟨final, run, path⟩ := endpoint_completed entry
  refine ⟨final, run, path, ?_⟩
  intro event member
  obtain ⟨childEvent, childMember, rfl⟩ := List.mem_map.mp member
  apply endpoint_event_granted entry
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp childMember
  exact Discv5.ENREndpoint.X86_64.event_granted (endpoint_entry entry) i

theorem zero_event_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {event : Discv5.Zero.X86_64.Observation}
    (granted : Discv5.Zero.X86_64.Granted (zeroAuthority g) (zeroCallState initial ready) event) :
    EventGranted g initial (zeroAccess event) := by
  have regs := zero_call_registers facts
  have slot := zero_slot_region entry facts
  have codeMember : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
  have stackRead : stack initial ∈ readRegions initial := by simp [readRegions]
  have tableWrite : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have ce : Discv5.Zero.X86_64.codeExtent (zeroCallState initial ready) = childCode initial .zero := by
    simp [Discv5.Zero.X86_64.codeExtent, childCode, childExtent, regs]
  have oe : Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready) = ⟨ready.regs.r12,448⟩ := by
    simp [Discv5.Zero.X86_64.outputExtent, regs]
  have re : Discv5.Zero.X86_64.returnSlot (zeroCallState initial ready) = stackSlice initial 96 8 := by
    simp [Discv5.Zero.X86_64.returnSlot, stackSlice, regs]
  refine ⟨⟨childCode initial .zero, codeMember, ?_⟩, ?_, ?_⟩
  · intro j bound
    obtain ⟨inside, permit⟩ := granted.1 j bound
    rw [ce] at inside
    exact ⟨inside, permit⟩
  · intro a n read j bound
    have childRead : event.read = some (a,n) := read
    obtain ⟨_, _, all⟩ := granted.2.1 a n childRead
    obtain ⟨inside, permit⟩ := all j bound
    rw [re] at inside
    exact ⟨stack initial, stackRead, returnPart.2 _ inside, permit⟩
  · intro a n write
    cases h : event.write with
    | none => simp [zeroAccess, h] at write
    | some p =>
      have eq : (p,1) = (a,n) := by simpa [zeroAccess, h] using write
      cases eq
      obtain ⟨inside, permit⟩ := granted.2.2 a h
      rw [oe] at inside
      refine ⟨tableLoan initial, tableWrite, ?_⟩
      intro j bound
      have zero : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (slot.2 a inside) (And.intro permit (Or.inr
          (output_outside_link entry (r := tableLoan initial) (by simp) (slot.2 a inside))))

theorem zero_actual_granted {g : Grants} {initial ready final : Cpu}
    {trace : List Discv5.Zero.X86_64.Observation} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready)
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace) :
    Replay initial.rip (continuation initial) (zeroCallState initial ready) (trace.map zeroAccess) final ∧
      AllGranted g initial (trace.map zeroAccess) := by
  have run := complete.1
  rw [(zero_call_registers facts).2.2.2.1] at run
  refine ⟨inline_zero_exact entry run, ?_⟩
  intro event member
  obtain ⟨childEvent, childMember, rfl⟩ := List.mem_map.mp member
  exact zero_event_granted entry facts
    ((X86_64.discv5_zero.equal.memorySafety (zeroAuthority g) _ _ _ (zero_entry entry facts) complete).1 childEvent childMember)

def equalReadAccess : Option Discv5.Model.ByteEqual.X86_64.DataRead → Option (Val × Nat)
  | none => none
  | some (.inputByte a) => some (a,1)
  | some (.returnWord a) => some (a,8)

theorem equal_observe_shape (s : Cpu) (site : Fin 14) :
    observe s (Discv5.Model.ByteEqual.X86_64.instructionAt site) =
      ⟨s.rip, (Discv5.Model.ByteEqual.X86_64.instructionAt site).len,
        equalReadAccess (Discv5.Model.ByteEqual.X86_64.dataRead s site), none⟩ := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def EqualLoansCovered (initial child : Cpu) : Prop :=
  RegionCovered (Discv5.Requirements.ByteEqual.X86_64.codeExtent child) (codeRegions initial) ∧
  RegionCovered (Discv5.Requirements.ByteEqual.X86_64.leftExtent child) (readRegions initial) ∧
  RegionCovered (Discv5.Requirements.ByteEqual.X86_64.rightExtent child) (readRegions initial) ∧
  RegionCovered (Discv5.Requirements.ByteEqual.X86_64.stackExtent child) (readRegions initial)

theorem equal_read_granted {g : Grants} {initial child : Cpu}
    (scope : EqualLoansCovered initial child) {read : Discv5.Model.ByteEqual.X86_64.DataRead}
    (allowed : Discv5.Requirements.ByteEqual.X86_64.ReadAllowed (equalAuthority g) child read) :
    ∀ a n, equalReadAccess (some read) = some (a,n) → ∀ j < n,
      ∃ loan ∈ readRegions initial, loan.Contains (a + BitVec.ofNat 64 j) ∧ g.read (a + BitVec.ofNat 64 j) := by
  intro a n eq j bound
  cases read with
  | inputByte address =>
    have pair : (address,1) = (a,n) := by simpa [equalReadAccess] using eq
    cases pair
    have zero : j = 0 := by omega
    subst j
    obtain ⟨inside, permit, canonical⟩ := allowed
    rcases inside with left | right
    · obtain ⟨loan, member, subset⟩ := scope.2.1
      exact ⟨loan, member, by simpa using subset _ left, by simpa using permit⟩
    · obtain ⟨loan, member, subset⟩ := scope.2.2.1
      exact ⟨loan, member, by simpa using subset _ right, by simpa using permit⟩
  | returnWord address =>
    have pair : (address,8) = (a,n) := by simpa [equalReadAccess] using eq
    cases pair
    obtain ⟨_, all⟩ := allowed
    obtain ⟨inside, permit, canonical⟩ := all j bound
    obtain ⟨loan, member, subset⟩ := scope.2.2.2
    exact ⟨loan, member, subset _ inside, permit⟩

theorem equal_trace_granted_aux {g : Grants} {initial child current final : Cpu} {sites : List (Fin 14)}
    (scope : EqualLoansCovered initial child)
    (run : Discv5.Model.ByteEqual.X86_64.Replay (childPC initial.rip .equal) current sites final)
    (reads : ∀ read ∈ Discv5.Model.ByteEqual.X86_64.dataReads current sites,
      Discv5.Requirements.ByteEqual.X86_64.ReadAllowed (equalAuthority g) child read)
    (code : ∀ site ∈ sites, ∀ j < (Discv5.Model.ByteEqual.X86_64.instructionAt site).len,
      (Discv5.Requirements.ByteEqual.X86_64.codeExtent child).Contains
        (Discv5.Model.ByteEqual.X86_64.sitePC (childPC initial.rip .equal) site + BitVec.ofNat 64 j) ∧
      g.exec (Discv5.Model.ByteEqual.X86_64.sitePC (childPC initial.rip .equal) site + BitVec.ofNat 64 j)) :
    AllGranted g initial (equalTrace current sites) := by
  induction run with
  | done => simp [equalTrace, AllGranted]
  | @next current final rest site here live fetched tail ih =>
    have tailReads : ∀ read ∈ Discv5.Model.ByteEqual.X86_64.dataReads
        (Discv5.Model.ByteEqual.X86_64.retire site current) rest,
        Discv5.Requirements.ByteEqual.X86_64.ReadAllowed (equalAuthority g) child read := by
      intro read member
      apply reads read
      simp only [Discv5.Model.ByteEqual.X86_64.dataReads, List.mem_append]
      exact Or.inr member
    have tailCode : ∀ site' ∈ rest, ∀ j < (Discv5.Model.ByteEqual.X86_64.instructionAt site').len,
        (Discv5.Requirements.ByteEqual.X86_64.codeExtent child).Contains
          (Discv5.Model.ByteEqual.X86_64.sitePC (childPC initial.rip .equal) site' + BitVec.ofNat 64 j) ∧
        g.exec (Discv5.Model.ByteEqual.X86_64.sitePC (childPC initial.rip .equal) site' + BitVec.ofNat 64 j) := by
      intro site' member j bound
      exact code site' (List.mem_cons_of_mem _ member) j bound
    intro event member
    simp only [equalTrace, List.mem_cons] at member
    rcases member with rfl | member
    · rw [equal_observe_shape]
      obtain ⟨region, regionMember, subset⟩ := scope.1
      refine ⟨⟨region, regionMember, ?_⟩, ?_, ?_⟩
      · intro j bound
        have h := code site (List.mem_cons_self) j bound
        rw [here]
        exact ⟨subset _ h.1, h.2⟩
      · intro a n read j bound
        cases h : Discv5.Model.ByteEqual.X86_64.dataRead current site with
        | none => simp [equalReadAccess, h] at read
        | some item =>
          have allowed : Discv5.Requirements.ByteEqual.X86_64.ReadAllowed (equalAuthority g) child item := by
            apply reads item
            simp [Discv5.Model.ByteEqual.X86_64.dataReads, h]
          exact equal_read_granted scope allowed a n (by simpa [h] using read) j bound
      · intro a n write
        simp at write
    · exact ih tailReads tailCode event member

theorem equal_loans_covered {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    EqualLoansCovered initial (equalCallState initial child) := by
  have regions := equal_regions entry run
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have leftPart := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 72 32 (by omega) (by simp [stateHeader])
  have rightPart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by simp [enrInput])
  have stackPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  refine ⟨⟨childCode initial .equal, by simp [codeRegions], ?_⟩,
    ⟨stateHeader initial, stateMember, ?_⟩, ⟨enrInput initial, enrMember, ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩⟩
  · intro p hit; simpa [regions.1] using hit
  · intro p hit
    rw [regions.2.1] at hit
    exact leftPart.2 p (by simpa [stateHeader] using hit)
  · intro p hit
    rw [regions.2.2.1] at hit
    exact rightPart.2 p (by simpa [enrInput] using hit)
  · intro p hit
    rw [regions.2.2.2] at hit
    exact stackPart.2 p hit

theorem equal_actual_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Replay initial.rip (continuation initial) (equalCallState initial child) (equalTrace (equalCallState initial child) sites) final ∧
      AllGranted g initial (equalTrace (equalCallState initial child) sites) := by
  have base := (equal_call_registers entry run).2.2.2.2
  have path : Discv5.Model.ByteEqual.X86_64.Replay (childPC initial.rip .equal) (equalCallState initial child) sites final := by
    simpa only [← base] using complete.1
  have safety := (X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ (equal_entry entry run)).2 final sites complete
  refine ⟨inline_equal_exact entry path, ?_⟩
  apply equal_trace_granted_aux (equal_loans_covered entry run) path safety.2.1
  intro site member j bound
  have h := safety.2.2 site member j bound
  rw [← base]
  exact ⟨h.1, h.2.1⟩

theorem caller_fetch_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site)
    {j : Nat} (bound : j < (instructionAt site).len) :
    (callerCode initial).Contains (sitePC initial.rip site + BitVec.ofNat 64 j) ∧
      g.exec (sitePC initial.rip site + BitVec.ofNat 64 j) := by
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have fit : ∀ site : Site, offsets[site.val]! + (instructionAt site).len ≤ Image.x86_64.length := by decide +kernel
  have inside := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show offsets[site.val]! + j < Image.x86_64.length by have := fit site; omega)
  have pos : (callerCode initial).Contains (sitePC initial.rip site + BitVec.ofNat 64 j) := by
    simpa [sitePC, callerCode, BitVec.ofNat_add, BitVec.add_assoc] using inside
  exact ⟨pos, (entry.codeGrant _ member _ pos).1⟩

theorem pure_event_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial (event initial.rip site) := by
  refine ⟨⟨callerCode initial, by simp [codeRegions], ?_⟩, ?_, ?_⟩
  · intro j bound; exact caller_fetch_granted entry site bound
  · intro a n read; simp [event] at read
  · intro a n write; simp [event] at write

theorem caller_read_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site)
    {address : Val} {width : Nat} {region : Region} (member : region ∈ readRegions initial)
    (inside : ∀ j < width, region.Contains (address + BitVec.ofNat 64 j)) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len, some (address,width), none⟩ := by
  refine ⟨⟨callerCode initial, by simp [codeRegions], ?_⟩, ?_, ?_⟩
  · intro j bound; exact caller_fetch_granted entry site bound
  · intro a n read j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read.symm
    exact ⟨region, member, inside j bound, (entry.readGrant _ member _ (inside j bound)).1⟩
  · intro a n write; simp at write

theorem caller_write_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site)
    {address : Val} {width : Nat} {region : Region} (member : region ∈ writeRegions initial)
    (inside : ∀ j < width, region.Contains (address + BitVec.ofNat 64 j)) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len, none, some (address,width)⟩ := by
  refine ⟨⟨callerCode initial, by simp [codeRegions], ?_⟩, ?_, ?_⟩
  · intro j bound; exact caller_fetch_granted entry site bound
  · intro a n read; simp at read
  · intro a n write
    simp only [Option.some.injEq, Prod.mk.injEq] at write
    obtain ⟨rfl, rfl⟩ := write.symm
    have length : ∀ site : Site, 0 < (instructionAt site).len := by decide +kernel
    have caller : (callerCode initial).Contains (sitePC initial.rip site) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (caller_fetch_granted entry site (length site)).1
    exact ⟨region, member, fun j bound =>
      ⟨inside j bound, (entry.writeGrant _ member _ (inside j bound)).1, Or.inl caller⟩⟩

theorem frame_setup_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    AllGranted g initial (prologueTrace initial 6 ++
      [observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩)] ++
      [event initial.rip ⟨7, by decide⟩, event initial.rip ⟨8, by decide⟩,
       event initial.rip ⟨9, by decide⟩, event initial.rip ⟨10, by decide⟩,
       event initial.rip ⟨11, by decide⟩]) := by
  rw [List.append_assoc]
  apply AllGranted.append (prologue_granted entry (by omega))
  intro item member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := pure_event_granted entry ⟨6, by decide⟩
    change EventGranted g initial (event initial.rip ⟨6, by decide⟩)
    exact h
  · exact pure_event_granted entry ⟨7, by decide⟩
  · exact pure_event_granted entry ⟨8, by decide⟩
  · exact pure_event_granted entry ⟨9, by decide⟩
  · exact pure_event_granted entry ⟨10, by decide⟩
  · exact pure_event_granted entry ⟨11, by decide⟩

theorem endpoint_call_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    EventGranted g initial (observe (setup5 initial) (instructionAt ⟨12, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨12, by decide⟩ (region := stack initial) (address := initial.regs.rsp - 96#64)
    (width := 8) (by simp [writeRegions]) (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := (native_setup entry).2.pc
  have sp := (setup_registers initial).2.2.2.2.2
  change EventGranted g initial ⟨(setup5 initial).rip,5,none,some ((setup5 initial).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem pop_event_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {n : Nat} (fit : n < 6) : EventGranted g initial (popEvent initial n) := by
  have inside : ∀ j < 8, (stack initial).Contains (spillAddress initial (6-n) + BitVec.ofNat 64 j) := by
    intro j bound
    exact slot_inside entry (by omega) (by omega) bound
  have h := caller_read_granted entry (popSite n) (region := stack initial)
    (address := spillAddress initial (6-n)) (width := 8) (by simp [readRegions]) inside
  have options : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h

theorem pop_trace_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {n : Nat} (fit : n ≤ 6) : AllGranted g initial (popTrace initial n) := by
  induction n with
  | zero => simp [AllGranted, popTrace]
  | succ n ih =>
    apply AllGranted.append (ih (by omega))
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact pop_event_granted entry (by omega)

theorem return_event_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    EventGranted g initial ⟨sitePC initial.rip ⟨116, by decide⟩, 1, some (initial.regs.rsp,8), none⟩ := by
  have member : returnSlot initial ∈ readRegions initial := by simp [readRegions]
  have inside : ∀ j < 8, (returnSlot initial).Contains (initial.regs.rsp + BitVec.ofNat 64 j) := by
    intro j bound
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) bound
  exact caller_read_granted entry ⟨116, by decide⟩ member inside

theorem pure_list_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (sites : List Site) :
    AllGranted g initial (sites.map (event initial.rip)) := by
  intro item member
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  exact pure_event_granted entry site

theorem rejected_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (reject : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 = 0#64) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ finished.regs.rax = 0#64 ∧ AllGranted g initial trace := by
  obtain ⟨child, run, childPath, childGrant⟩ := endpoint_actual_granted entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry, reject] at status
  change child.regs.rax = 0#64 at status
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [status, if_pos] at branch
  have released := release_frame entry branch.2
  have sp : (releasedState initial child).regs.rsp = spillAddress initial 6 := by
    change child.regs.rsp + 40#64 = _
    rw [returned_stack initial child run]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    have eq : 88#64 = 48#64 + 40#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have zero : afterPop initial (releasedState initial child) 0 = releasedState initial child := by
    change {releasedState initial child with regs := {(releasedState initial child).regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have saved (i : Nat) (hi : i < 6) : (releasedState initial child).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) :=
    returned_saved_word entry run hi
  have link : (releasedState initial child).mem.readSize .q initial.regs.rsp = continuation initial := by
    change child.mem.readSize .q initial.regs.rsp = continuation initial
    exact returned_return_slot entry run
  have final := finish (s := releasedState initial child) entry released.2.live released.2.image saved link
  rw [zero] at final
  have regs := finish_registers initial (releasedState initial child)
  have before := ((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)
  have full := (((((before.append childPath).append tested.1).append branch.1).append released.1).append final)
  refine ⟨_, _, full, rfl, regs.2.2.2.2.2.2.2.trans status, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · apply AllGranted.append
          · apply AllGranted.append
            · exact frame_setup_granted entry
            · intro item member
              simp only [List.mem_singleton] at member
              subst item
              exact endpoint_call_granted entry
          · exact childGrant
        · simpa using pure_list_granted entry [⟨13, by decide⟩]
      · simpa using pure_list_granted entry [⟨14, by decide⟩]
    · simpa using pure_list_granted entry [⟨109, by decide⟩]
  · apply AllGranted.append (pop_trace_granted entry (by omega))
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact return_event_granted entry

theorem rejected_prefix_granted {g : Grants} {initial middle : Cpu} {trace : List Access}
    (entry : Entry g initial enr)
    (reject : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 = 0#64)
    (path : Replay initial.rip (continuation initial) initial trace middle) :
    AllGranted g initial trace := by
  obtain ⟨finished, fullTrace, full, returned, _, granted⟩ := rejected_native_granted entry reject
  obtain ⟨suffix, eq, _⟩ := path.completion_suffix full returned
  intro event member
  apply granted event
  rw [eq]
  exact List.mem_append_left suffix member

theorem equal_call_granted {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (accepted : child.regs.rax ≠ 0#64) :
    EventGranted g initial (observe (equalArg4 initial child) (instructionAt ⟨19, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨19, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := equal_prepare entry run accepted
  have pc := cursor.pc
  have sp := (equal_arguments entry run).2.2.2
  change EventGranted g initial ⟨(equalArg4 initial child).rip,5,none,
    some ((equalArg4 initial child).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem equal_load_granted {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    EventGranted g initial ⟨sitePC initial.rip ⟨15, by decide⟩, 4,
      some (({base := some .r15, disp := 8} : Ea).addr (acceptedState initial child)
        ((acceptedState initial child).rip + 4#64), 8), none⟩ := by
  have regs := endpoint_return_registers initial child run
  have addr : ({base := some .r15, disp := 8} : Ea).addr (acceptedState initial child)
      ((acceptedState initial child).rip + 4#64) = scratchBase initial + 8#64 := by
    simp [Ea.addr, Ea.offset, acceptedState, testRax, Cpu.setRip, Regs.get, regs.1, scratchBase]
  rw [addr]
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have inside : ∀ j < 8, (scratch initial).Contains (scratchBase initial + 8#64 + BitVec.ofNat 64 j) := by
    intro j bound
    have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+j < 32 by omega)
    simpa [scratch, BitVec.ofNat_add, BitVec.add_assoc] using hit
  exact caller_read_granted entry ⟨15, by decide⟩ member inside

theorem equal_prepare_granted {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (accepted : child.regs.rax ≠ 0#64) :
    ∃ events, Replay initial.rip (continuation initial) child events (equalArg4 initial child) ∧
      AllGranted g initial events := by
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [accepted] at branch
  have cursor : Cursor initial ⟨15, by decide⟩ (acceptedState initial child) := branch.2
  have ⟨a, ac⟩ := cursor.loadAt (j := ⟨16, by decide⟩) entry .rdi {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨16, by decide⟩ (equalArg1 initial child) at ac
  have ⟨b, bc⟩ := ac.addAt (j := ⟨17, by decide⟩) entry .rdi 72 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨17, by decide⟩ (equalArg2 initial child) at bc
  have ⟨c, cc⟩ := bc.moveAt (j := ⟨18, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨18, by decide⟩ (equalArg3 initial child) at cc
  have ⟨d, _⟩ := cc.immAt (j := ⟨19, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  refine ⟨_, (((((tested.1.append branch.1).append a).append b).append c).append d), ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · apply AllGranted.append
          · simpa using pure_list_granted entry [⟨13, by decide⟩]
          · simpa using pure_list_granted entry [⟨14, by decide⟩]
        · intro item member
          simp only [List.mem_singleton] at member
          subst item
          exact equal_load_granted entry run
      · simpa using pure_list_granted entry [⟨16, by decide⟩]
    · simpa using pure_list_granted entry [⟨17, by decide⟩]
  · simpa using pure_list_granted entry [⟨18, by decide⟩]

theorem equal_result_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    ∃ events, Replay initial.rip (continuation initial) final events (resultTest initial final) ∧
      AllGranted g initial events := by
  have ⟨a, ac⟩ := (equal_return_cursor entry run complete).moveAt (j := ⟨21, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨21, by decide⟩ (resultMove initial final) at ac
  have ⟨b, bc⟩ := ac.zeroAt (j := ⟨22, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨22, by decide⟩ (resultZero initial final) at bc
  have ⟨c, _, _⟩ := bc.testRegisterAt (j := ⟨23, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  refine ⟨_, (a.append b).append c, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · simpa using pure_list_granted entry [⟨20, by decide⟩]
    · simpa using pure_list_granted entry [⟨21, by decide⟩]
  · simpa using pure_list_granted entry [⟨22, by decide⟩]

theorem self_finish_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (self : final.regs.rax ≠ 0#64) :
    ∃ events, Replay initial.rip (continuation initial) final events (finishState initial (selfReleasedState initial final)) ∧
      AllGranted g initial events := by
  obtain ⟨events, tested, grants⟩ := equal_result_granted entry run complete
  have branch := equal_decision entry run complete
  simp only [self] at branch
  have released := release_frame entry branch.2
  have sp : (selfReleasedState initial final).regs.rsp = spillAddress initial 6 := by
    change final.regs.rsp + 40#64 = _
    rw [equal_return_stack entry run complete]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    have eq : 88#64 = 48#64 + 40#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have zero : afterPop initial (selfReleasedState initial final) 0 = selfReleasedState initial final := by
    change {selfReleasedState initial final with regs := {(selfReleasedState initial final).regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have saved (i : Nat) (hi : i < 6) : (selfReleasedState initial final).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := by
    change final.mem.readSize .q (spillAddress initial (i+1)) = _
    exact equal_saved_word entry run complete hi
  have link : (selfReleasedState initial final).mem.readSize .q initial.regs.rsp = continuation initial := by
    change final.mem.readSize .q initial.regs.rsp = continuation initial
    exact equal_caller_return entry run complete
  have finished := finish (s := selfReleasedState initial final) entry released.2.live released.2.image saved link
  rw [zero] at finished
  refine ⟨_, ((tested.append branch.1).append released.1).append finished, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append grants
      simpa using pure_list_granted entry [⟨23, by decide⟩]
    · simpa using pure_list_granted entry [⟨109, by decide⟩]
  · apply AllGranted.append (pop_trace_granted entry (by omega))
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact return_event_granted entry

theorem self_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  obtain ⟨child, run, childPath, childGrant⟩ := endpoint_actual_granted entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, setupGrant⟩ := equal_prepare_granted entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, complete, _, _, semantic, _, _⟩ := equal_completed entry run
  have self' : final.regs.rax ≠ 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact self
  obtain ⟨equalPath, equalGrant⟩ := equal_actual_granted entry run complete
  obtain ⟨_, tail, tailGrant⟩ := self_finish_granted entry run complete self'
  have before := (((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)).append childPath
  have full := (((before.append setupPath).append callPath).append equalPath).append tail
  refine ⟨_, _, full, rfl, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · apply AllGranted.append
          · apply AllGranted.append
            · exact frame_setup_granted entry
            · intro item member
              simp only [List.mem_singleton] at member
              subst item
              exact endpoint_call_granted entry
          · exact childGrant
        · exact setupGrant
      · intro item member
        simp only [List.mem_singleton] at member
        subst item
        exact equal_call_granted entry run accepted'
    · exact equalGrant
  · exact tailGrant

theorem self_prefix_granted {g : Grants} {initial middle : Cpu} {trace : List Access}
    (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64)
    (path : Replay initial.rip (continuation initial) initial trace middle) :
    AllGranted g initial trace := by
  obtain ⟨finished, fullTrace, full, returned, granted⟩ := self_native_granted entry accepted self
  obtain ⟨suffix, eq, _⟩ := path.completion_suffix full returned
  intro event member
  apply granted event
  rw [eq]
  exact List.mem_append_left suffix member

def FrameGranted (g : Grants) (s : Cpu) (event : Access) : Prop :=
  (∀ j < event.length, ∃ code ∈ codeRegions s,
    code.Contains (event.pc + BitVec.ofNat 64 j) ∧ g.exec (event.pc + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.read = some (a,n) → ∀ j < n, ∃ loan ∈ readRegions s,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.read (a + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.write = some (a,n) → ∀ j < n, ∃ loan ∈ writeRegions s,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.write (a + BitVec.ofNat 64 j) ∧
    FrameWritable s event (a + BitVec.ofNat 64 j))

def AllFrameGranted (g : Grants) (s : Cpu) (events : List Access) : Prop :=
  ∀ e ∈ events, FrameGranted g s e

theorem FrameGranted.byteGranted {g : Grants} {s : Cpu} {e : Access}
    (fence : FrameGranted g s e) : ByteGranted g s e := by
  refine ⟨fence.1, fence.2.1, ?_⟩
  intro a n written j bound
  obtain ⟨loan, listed, included, granted, _⟩ := fence.2.2 a n written j bound
  exact ⟨loan, listed, included, granted⟩

/-- Per-byte form accommodates child contracts that classify each fetch byte independently. -/
theorem EventGranted.byteGranted {g : Grants} {s : Cpu} {event : Access}
    (h : EventGranted g s event) : FrameGranted g s event := by
  obtain ⟨⟨code, member, fetched⟩, reads, writes⟩ := h
  refine ⟨?_, reads, ?_⟩
  · intro j bound
    exact ⟨code, member, fetched j bound⟩
  · intro a n write j bound
    obtain ⟨loan, member, granted⟩ := writes a n write
    exact ⟨loan, member, granted j bound⟩

def findAccess (a : Discv5.NodeFind.X86_64.Access) : Access := ⟨a.pc, a.length, a.read, a.write⟩

theorem find_event_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (e : Discv5.NodeFind.X86_64.Access)
    (granted : Discv5.NodeFind.X86_64.Granted (findAuthority g) (findCallState initial final) e) :
    FrameGranted g initial (findAccess e) := by
  have reg := find_regions entry run complete
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have context := forward_slice (scratch initial) (entry.readValid _ scratchMember) 8 8 (by omega) (by change 8 + 8 ≤ 32; omega)
  have needle := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0 + 32 ≤ 128; omega)
  have frame := stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)
  have ret := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro j fit
    obtain ⟨code, permit⟩ := granted.1 j fit
    rcases code with caller | callee
    · exact ⟨childCode initial .find, by simp [codeRegions], by simpa only [reg.1] using caller, permit⟩
    · exact ⟨childCode initial .equal, by simp [codeRegions], by simpa only [reg.2.1] using callee, permit⟩
  · intro a n read j fit
    have r : e.read = some (a,n) := read
    obtain ⟨region, permit⟩ := granted.2.1 a n r j fit
    rcases region with ctx | id | table | stk | slot
    · rw [reg.2.2.1] at ctx
      exact ⟨scratch initial, scratchMember, context.2 _ (by simpa [scratch] using ctx), permit⟩
    · rw [reg.2.2.2.1] at id
      exact ⟨enrInput initial, enrMember, needle.2 _ (by simpa [enrInput] using id), permit⟩
    · exact ⟨tableLoan initial, by simp [readRegions], by simpa only [reg.2.2.2.2.1] using table, permit⟩
    · rw [reg.2.2.2.2.2.1] at stk
      exact ⟨stack initial, by simp [readRegions], frame.2 _ stk, permit⟩
    · rw [reg.2.2.2.2.2.2] at slot
      exact ⟨stack initial, by simp [readRegions], ret.2 _ slot, permit⟩
  · intro a n write j fit
    have w : e.write = some (a,n) := write
    obtain ⟨region, permit⟩ := granted.2.2 a n w j fit
    rw [reg.2.2.2.2.2.1] at region
    exact ⟨stack initial, by simp [writeRegions], frame.2 _ region, permit, Or.inr
      (stack_slices_separate entry (a := 160) (b := 96) (aw := 64) (bw := 8) (by omega) (by omega) (by omega) _ region)⟩

theorem find_prepare_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (different : final.regs.rax = 0#64) :
    ∃ events, Replay initial.rip (continuation initial) final events (findArg2 initial final) ∧
      AllGranted g initial events := by
  obtain ⟨_, tested, testGrant⟩ := equal_result_granted entry run complete
  have branch := equal_decision entry run complete
  simp only [different, if_pos] at branch
  have cursor : Cursor initial ⟨24, by decide⟩ (differentState initial final) := branch.2
  have ⟨a, ac⟩ := cursor.moveAt (j := ⟨25, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨25, by decide⟩ (findArg1 initial final) at ac
  have ⟨b, _⟩ := ac.moveAt (j := ⟨26, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  refine ⟨_, ((tested.append branch.1).append a).append b, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append testGrant
      simpa using pure_list_granted entry [⟨23, by decide⟩]
    · simpa using pure_list_granted entry [⟨24, by decide⟩]
  · simpa using pure_list_granted entry [⟨25, by decide⟩]

theorem find_call_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (different : final.regs.rax = 0#64) :
    EventGranted g initial (observe (findArg2 initial final) (instructionAt ⟨26, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨26, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := find_prepare entry run complete different
  have pc := cursor.pc
  have sp : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run complete
  change EventGranted g initial ⟨(findArg2 initial final).rip,5,none,
    some ((findArg2 initial final).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem find_trace_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {trace : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found trace) :
    ∀ event ∈ trace.map findAccess, FrameGranted g initial event := by
  intro event member
  obtain ⟨childEvent, childMember, rfl⟩ := List.mem_map.mp member
  have granted := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _ (find_entry entry run complete) done).1 childEvent childMember
  exact find_event_granted entry run complete childEvent granted

theorem find_site_observe (s : Cpu) (site : Discv5.NodeFind.X86_64.Site) :
    observe s (Discv5.NodeFind.X86_64.instructionAt site) =
      findAccess (Discv5.NodeFind.X86_64.observe s (Discv5.NodeFind.X86_64.instructionAt site)) := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 ∨ val = 16 ∨ val = 17 ∨ val = 18 ∨ val = 19 ∨ val = 20 ∨ val = 21 ∨ val = 22 ∨ val = 23 ∨ val = 24 ∨ val = 25 ∨ val = 26 ∨ val = 27 ∨ val = 28 ∨ val = 29 ∨ val = 30 ∨ val = 31 ∨ val = 32 ∨ val = 33 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem find_equal_site_observe (s : Cpu) (site : Fin 14) :
    observe s (Discv5.Model.ByteEqual.X86_64.instructionAt site) =
      findAccess (Discv5.NodeFind.X86_64.observe s (Discv5.Model.ByteEqual.X86_64.instructionAt site)) := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem find_entry_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64) :
    ∃ child final sites trace,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites ∧
      Replay initial.rip (continuation initial) initial trace (findCallState initial final) ∧
      AllGranted g initial trace := by
  obtain ⟨child, run, childPath, childGrant⟩ := endpoint_actual_granted entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, setupGrant⟩ := equal_prepare_granted entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, complete, _, _, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨equalPath, equalGrant⟩ := equal_actual_granted entry run complete
  obtain ⟨_, findPath, findGrant⟩ := find_prepare_granted entry run complete different'
  have findCall := native_find_call entry run complete different'
  have before := (((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)).append childPath
  have full := ((((before.append setupPath).append callPath).append equalPath).append findPath).append findCall
  refine ⟨child, final, sites, _, run, complete, full, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · apply AllGranted.append
          · apply AllGranted.append
            · apply AllGranted.append
              · exact frame_setup_granted entry
              · intro item member
                simp only [List.mem_singleton] at member
                subst item
                exact endpoint_call_granted entry
            · exact childGrant
          · exact setupGrant
        · intro item member
          simp only [List.mem_singleton] at member
          subst item
          exact equal_call_granted entry run accepted'
      · exact equalGrant
    · exact findGrant
  · intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact find_call_granted entry run complete different'

theorem find_observe_classified (s : Cpu) (i : Instr)
    (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site)) :
    observe s i = findAccess (Discv5.NodeFind.X86_64.observe s i) := by
  rcases classified with ⟨site, rfl⟩ | ⟨site, rfl⟩
  · exact find_site_observe s site
  · exact find_equal_site_observe s site

theorem find_step_exact {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial enr) (live : current.ms = none)
    (fetched : Discv5.NodeFind.X86_64.fetch (childPC initial.rip .find) current = some i)
    (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site)) :
    Replay initial.rip (continuation initial) current
      [findAccess (Discv5.NodeFind.X86_64.observe current i)] (step i current) := by
  have h : Replay initial.rip (continuation initial) current [observe current i] (step i current) :=
    .next live (find_fetch_away entry fetched) (find_linked_fetch fetched) (.done _)
  simpa only [find_observe_classified current i classified] using h

inductive FindClassified (base stop : Val) : Cpu → List Discv5.NodeFind.X86_64.Access → Cpu → Prop where
  | done (s : Cpu) : FindClassified base stop s [] s
  | next {s t : Cpu} {i : Instr} {events : List Discv5.NodeFind.X86_64.Access}
      (live : s.ms = none) (inside : s.rip ≠ stop)
      (fetched : Discv5.NodeFind.X86_64.fetch base s = some i)
      (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
        (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site))
      (rest : FindClassified base stop (step i s) events t) :
      FindClassified base stop s (Discv5.NodeFind.X86_64.observe s i :: events) t

theorem inline_find_classified {g : Grants} {initial u v : Cpu} {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr)
    (run : FindClassified (childPC initial.rip .find) stop u events v) :
    Replay initial.rip (continuation initial) u (events.map findAccess) v := by
  induction run with
  | done => exact .done _
  | @next current final i tail live inside fetched classified rest ih =>
    have first := find_step_exact entry live fetched classified
    simpa only [List.map_cons, List.singleton_append] using first.append ih

theorem find_loaded_fetched_classified {base : Val} {current : Cpu} {i : Instr}
    (callerImage : Discv5.NodeFind.X86_64.ImageLoaded (childPC base .find) current.mem)
    (equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC base .equal) current.mem)
    (fetched : Discv5.NodeFind.X86_64.fetch (childPC base .find) current = some i) :
    (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site) := by
  rcases find_fetch_sites fetched with ⟨off, member, pc⟩ | ⟨site, pc, equalFetch⟩
  · have siteExists : ∀ off ∈ Discv5.NodeFind.X86_64.offsets,
        ∃ site : Discv5.NodeFind.X86_64.Site, off = Discv5.NodeFind.X86_64.offsets[site.val]! := by decide +kernel
    obtain ⟨site, offset⟩ := siteExists off member
    have here : current.rip = Discv5.NodeFind.X86_64.sitePC (childPC base .find) site := by
      simpa only [Discv5.NodeFind.X86_64.sitePC, ← offset] using pc
    have expected := Discv5.NodeFind.X86_64.fetch_site (childPC base .find) current site callerImage here
    exact Or.inl ⟨site, Option.some.inj (fetched.symm.trans expected)⟩
  · have expected := Discv5.Model.ByteEqual.X86_64.fetch_instruction equalImage site pc
    exact Or.inr ⟨site, Option.some.inj (equalFetch.symm.trans expected)⟩

inductive FindKind : Instr → Prop where
  | common {i : Instr} : Discv5.IPFits.X86_64.Kind i → FindKind i
  | xorByte (r : GPR) (ea : Ea) (n : Nat) : FindKind ⟨.bin .xor .b (.reg r) (.mem ea), n⟩

theorem find_kind_of_site (site : Discv5.NodeFind.X86_64.Site) :
    FindKind (Discv5.NodeFind.X86_64.instructionAt site) := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 ∨ val = 16 ∨ val = 17 ∨ val = 18 ∨ val = 19 ∨ val = 20 ∨ val = 21 ∨ val = 22 ∨ val = 23 ∨ val = 24 ∨ val = 25 ∨ val = 26 ∨ val = 27 ∨ val = 28 ∨ val = 29 ∨ val = 30 ∨ val = 31 ∨ val = 32 ∨ val = 33 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .common (.push _ _) | exact .common (.pop _ _) | exact .common (.call _) | exact .common (.dec _ _) | exact .common (.incReg _ _) | exact .common (.setcc _ _ _) | exact .common (.cmpByte _ _ _) | exact .common (.ro (by constructor)) | exact .xorByte _ _ _

theorem find_kind_of_equal_site (site : Fin 14) :
    FindKind (Discv5.Model.ByteEqual.X86_64.instructionAt site) := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .common (.push _ _) | exact .common (.pop _ _) | exact .common (.call _) | exact .common (.dec _ _) | exact .common (.incReg _ _) | exact .common (.setcc _ _ _) | exact .common (.cmpByte _ _ _) | exact .common (.ro (by constructor)) | exact .xorByte _ _ _

theorem find_kind_classified {i : Instr}
    (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site)) : FindKind i := by
  rcases classified with ⟨site, rfl⟩ | ⟨site, rfl⟩
  · exact find_kind_of_site site
  · exact find_kind_of_equal_site site

theorem find_write_agree (s : Cpu) {i : Instr}
    (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site)) :
    (Discv5.IPFits.X86_64.observe s i).write = (Discv5.NodeFind.X86_64.observe s i).write := by
  rcases classified with ⟨site, rfl⟩ | ⟨site, rfl⟩
  · cases site with
    | mk val bound =>
      have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 ∨ val = 16 ∨ val = 17 ∨ val = 18 ∨ val = 19 ∨ val = 20 ∨ val = 21 ∨ val = 22 ∨ val = 23 ∨ val = 24 ∨ val = 25 ∨ val = 26 ∨ val = 27 ∨ val = 28 ∨ val = 29 ∨ val = 30 ∨ val = 31 ∨ val = 32 ∨ val = 33 := by omega
      rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases site with
    | mk val bound =>
      have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 := by omega
      rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
theorem find_instruction_frame {s : Cpu} {i : Instr} (live : s.ms = none)
    (classified : (∃ site : Discv5.NodeFind.X86_64.Site, i = Discv5.NodeFind.X86_64.instructionAt site) ∨
      (∃ site : Fin 14, i = Discv5.Model.ByteEqual.X86_64.instructionAt site))
    (a : Val) (outside : ∀ p n, (Discv5.NodeFind.X86_64.observe s i).write = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read a = s.mem.read a := by
  have kind := find_kind_classified classified
  cases kind with
  | common h =>
    apply Discv5.IPFits.X86_64.Kind.memEffect h s a live
    intro p n write j bound
    apply outside p n _ j bound
    simpa only [← find_write_agree s classified] using write
  | xorByte r ea n =>
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
    repeat' first | rfl | split

theorem find_replay_classified {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    {u v : Cpu} {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (replay : Discv5.NodeFind.X86_64.Replay (childPC initial.rip .find) stop u events v)
    (frame : Discv5.NodeFind.X86_64.Frame (findCallState initial final) u.mem)
    (grants : ∀ e ∈ events, Discv5.NodeFind.X86_64.Granted (findAuthority g) (findCallState initial final) e) :
    FindClassified (childPC initial.rip .find) stop u events v ∧
      Discv5.NodeFind.X86_64.Frame (findCallState initial final) v.mem := by
  induction replay with
  | done => exact ⟨.done _, frame⟩
  | @next current last inst tail live outside fetched rest ih =>
    have childEntry := find_entry entry run complete
    have regs := find_call_registers entry run complete
    have caller := frame.caller childEntry
    rw [regs.2.2.2] at caller
    have callee := frame.callee childEntry
    rw [regs.2.2.2, find_target_equal] at callee
    have classified := find_loaded_fetched_classified caller callee fetched
    have grant := grants _ (List.mem_cons_self ..)
    have nextFrame : Discv5.NodeFind.X86_64.Frame (findCallState initial final) (step inst current).mem := by
      intro p away
      rw [find_instruction_frame live classified p]
      · exact frame p away
      · intro address width write j bound eq
        exact away (eq ▸ (grant.2.2 address width write j bound).1)
    have later := ih nextFrame (fun e member => grants e (List.mem_cons_of_mem _ member))
    exact ⟨.next live outside fetched classified later.1, later.2⟩

theorem find_actual_exact_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Replay initial.rip (continuation initial) (findCallState initial final) (events.map findAccess) found ∧
      (∀ event ∈ events.map findAccess, FrameGranted g initial event) := by
  have regs := find_call_registers entry run complete
  have childReplay : Discv5.NodeFind.X86_64.Replay (childPC initial.rip .find)
      (Discv5.NodeFind.X86_64.continuation (findCallState initial final))
      (findCallState initial final) events found := by
    simpa only [← regs.2.2.2] using done.1
  have grants := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _ (find_entry entry run complete) done).1
  have classified := find_replay_classified entry run complete childReplay (fun _ _ => rfl) grants
  exact ⟨inline_find_classified entry classified.1, find_trace_granted entry run complete done⟩

def CountLoansCovered (initial child : Cpu) : Prop :=
  RegionCovered (Discv5.Requirements.NodeCount.X86_64.codeExtent child) (codeRegions initial) ∧
  RegionCovered (Discv5.Requirements.NodeCount.X86_64.scratchExtent child) (readRegions initial) ∧
  RegionCovered (Discv5.Requirements.NodeCount.X86_64.tableExtent child) (readRegions initial) ∧
  RegionCovered (Discv5.Requirements.NodeCount.X86_64.stackExtent child) (readRegions initial)

def countReadAccess : Option Discv5.Model.NodeCount.X86_64.DataRead → Option (Address × Nat)
  | none => none
  | some (.input address width) => some (address,width)
  | some (.returnWord address) => some (address,8)

theorem count_read_granted {g : Grants} {initial child : Cpu}
    (scope : CountLoansCovered initial child) {read : Discv5.Model.NodeCount.X86_64.DataRead}
    (allowed : Discv5.Requirements.NodeCount.X86_64.ReadAllowed (countAuthority g) child read) :
    ∀ a n, countReadAccess (some read) = some (a,n) → ∀ j < n,
      ∃ loan ∈ readRegions initial, loan.Contains (a + BitVec.ofNat 64 j) ∧ g.read (a + BitVec.ofNat 64 j) := by
  intro a n eq j bound
  cases read with
  | input address width =>
    have pair : (address,width) = (a,n) := by simpa [countReadAccess] using eq
    cases pair
    obtain ⟨_, spans, permit⟩ := allowed
    rcases spans with scratch | table
    · obtain ⟨region, member, subset⟩ := scope.2.1
      exact ⟨region, member, subset _ (scratch j bound), (permit j bound).1⟩
    · obtain ⟨region, member, subset⟩ := scope.2.2.1
      exact ⟨region, member, subset _ (table j bound), (permit j bound).1⟩
  | returnWord address =>
    have pair : (address,8) = (a,n) := by simpa [countReadAccess] using eq
    cases pair
    obtain ⟨_, span, permit⟩ := allowed
    obtain ⟨region, member, subset⟩ := scope.2.2.2
    exact ⟨region, member, subset _ (span j bound), (permit j bound).1⟩

theorem count_site_observe (s : Cpu) (site : Fin 31) :
    observe s (Discv5.Model.NodeCount.X86_64.instructionAt site) =
      ⟨s.rip, (Discv5.Model.NodeCount.X86_64.instructionAt site).len,
        countReadAccess (Discv5.Model.NodeCount.X86_64.observe (Discv5.Model.NodeCount.X86_64.instructionAt site) s).2, none⟩ := by
  cases site with
  | mk val bound =>
    have options : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 ∨ val = 10 ∨ val = 11 ∨ val = 12 ∨ val = 13 ∨ val = 14 ∨ val = 15 ∨ val = 16 ∨ val = 17 ∨ val = 18 ∨ val = 19 ∨ val = 20 ∨ val = 21 ∨ val = 22 ∨ val = 23 ∨ val = 24 ∨ val = 25 ∨ val = 26 ∨ val = 27 ∨ val = 28 ∨ val = 29 ∨ val = 30 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def countWidths : List (Val × Nat) :=
  (List.finRange 31).map fun site =>
    (BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]!,
      (Discv5.Model.NodeCount.X86_64.instructionAt site).len)

private def countWidth (offset : Val) : Nat := (countWidths.lookup offset).getD 0

private theorem count_width_site (site : Fin 31) :
    countWidth (BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]!) =
      (Discv5.Model.NodeCount.X86_64.instructionAt site).len := by
  have width : ∀ i : Fin 31,
      countWidth (BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[i.val]!) =
        (Discv5.Model.NodeCount.X86_64.instructionAt i).len := by decide +kernel
  exact width site

def countAccess (base : Val) (event : Discv5.Model.NodeCount.X86_64.Observation) : Access :=
  ⟨event.1, countWidth (event.1 - base), countReadAccess event.2, none⟩

theorem count_replay_granted {g : Grants} {initial child u v : Cpu}
    {trace : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (childEntry : Discv5.Requirements.NodeCount.X86_64.Entry (countAuthority g) child)
    (base : child.rip = childPC initial.rip .count) (scope : CountLoansCovered initial child)
    (run : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count) u trace v)
    (reads : ∀ read ∈ trace.filterMap Prod.snd, Discv5.Requirements.NodeCount.X86_64.ReadAllowed (countAuthority g) child read) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧
      AllGranted g initial events ∧ events.length = trace.length ∧
      events = trace.map (countAccess child.rip) := by
  induction run with
  | done => exact ⟨[], .done _, by simp [AllGranted], rfl, rfl⟩
  | @next current last tail site here live fetched rest ih =>
    let d := BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]! - 704#64
    have member : d ∈ countDeltas := List.mem_map.mpr ⟨site, List.mem_finRange site, rfl⟩
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp [d, Discv5.Model.NodeCount.X86_64.sitePC, childPC, childOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]
    have region : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
    have bounds : ∀ i : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[i.val]! <
        Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
    have pos : (childCode initial .count).Contains current.rip := by
      rw [here]
      unfold Discv5.Model.NodeCount.X86_64.sitePC
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds site)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := count_outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some (Discv5.Model.NodeCount.X86_64.instructionAt site) := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, fetched]
    have tailReads : ∀ read ∈ tail.filterMap Prod.snd, Discv5.Requirements.NodeCount.X86_64.ReadAllowed (countAuthority g) child read := by
      intro read listed
      apply reads read
      simp only [List.filterMap_cons]
      split <;> simp_all
    obtain ⟨events, path, tailGrant, length, exactTail⟩ := ih tailReads
    refine ⟨_, .next live away outer path, ?_, by simpa using congrArg Nat.succ length, ?_⟩
    · intro e listed
      simp only [List.mem_cons] at listed
      rcases listed with rfl | listed
      · rw [count_site_observe]
        obtain ⟨code, codeMember, codeSubset⟩ := scope.1
        refine ⟨⟨code, codeMember, ?_⟩, ?_, ?_⟩
        · intro j bound
          change j < (Discv5.Model.NodeCount.X86_64.instructionAt site).len at bound
          have extent : ∀ site : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[site.val]! +
              (Discv5.Model.NodeCount.X86_64.instructionAt site).len ≤ 99 := by decide +kernel
          have inside : (Discv5.Requirements.NodeCount.X86_64.codeExtent child).Contains
              (current.rip + BitVec.ofNat 64 j) := by
            rw [here, ← base]
            have q := Discv5.Bucket.X86_64.offset_in childEntry.codeValid (show
              Discv5.Model.NodeCount.X86_64.offsets[site.val]! + j < 99 by have := extent site; omega)
            simpa [Discv5.Requirements.NodeCount.X86_64.codeExtent,
              Discv5.Model.NodeCount.X86_64.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using q
          exact ⟨codeSubset _ inside, (childEntry.codeExecutable _ inside).1⟩
        · intro a n read j bound
          cases h : (Discv5.Model.NodeCount.X86_64.observe (Discv5.Model.NodeCount.X86_64.instructionAt site) current).2 with
          | none => simp [countReadAccess, h] at read
          | some item =>
            have allowed : Discv5.Requirements.NodeCount.X86_64.ReadAllowed (countAuthority g) child item := by
              apply reads item
              simp [h]
            exact count_read_granted scope allowed a n (by simpa [h] using read) j bound
        · intro a n write
          simp at write
      · exact tailGrant e listed

    · simp only [List.map_cons, exactTail, List.cons.injEq, and_true]
      rw [count_site_observe]
      change (⟨current.rip, (Discv5.Model.NodeCount.X86_64.instructionAt site).len,
        countReadAccess (Discv5.Model.NodeCount.X86_64.observe
          (Discv5.Model.NodeCount.X86_64.instructionAt site) current).2, none⟩ : Access) =
        ⟨current.rip, countWidth (current.rip - child.rip),
          countReadAccess (Discv5.Model.NodeCount.X86_64.observe
            (Discv5.Model.NodeCount.X86_64.instructionAt site) current).2, none⟩
      have offset : current.rip - child.rip =
          BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]! := by
        rw [here, ← base]
        unfold Discv5.Model.NodeCount.X86_64.sitePC
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [offset, count_width_site]

theorem count_scope {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (regions : Discv5.Requirements.NodeCount.X86_64.codeExtent child = childCode initial .count ∧
      Discv5.Requirements.NodeCount.X86_64.scratchExtent child = ⟨scratchBase initial,16⟩ ∧
      Discv5.Requirements.NodeCount.X86_64.tableExtent child = tableLoan initial ∧
      Discv5.Requirements.NodeCount.X86_64.stackExtent child = stackSlice initial 96 8) :
    CountLoansCovered initial child := by
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have scratchPart := forward_slice (scratch initial) (entry.readValid _ scratchMember) 0 16 (by omega) (by change 0 + 16 ≤ 32; omega)
  have stackPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  refine ⟨⟨childCode initial .count, by simp [codeRegions], ?_⟩,
    ⟨scratch initial, scratchMember, ?_⟩, ⟨tableLoan initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩⟩
  · intro p h; simpa only [regions.1] using h
  · intro p h
    rw [regions.2.1] at h
    exact scratchPart.2 p (by simpa [scratch] using h)
  · intro p h; simpa only [regions.2.2.1] using h
  · intro p h
    rw [regions.2.2.2] at h
    exact stackPart.2 p h

theorem count_completed_granted {g : Grants} {initial child final : Cpu}
    {trace : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (childEntry : Discv5.Requirements.NodeCount.X86_64.Entry (countAuthority g) child)
    (base : child.rip = childPC initial.rip .count) (scope : CountLoansCovered initial child)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed child final trace) :
    ∃ events, Replay initial.rip (continuation initial) child events final ∧
      AllGranted g initial events ∧ events.length = trace.length ∧
      events = trace.map (countAccess child.rip) := by
  have native : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count) child trace final := by
    simpa only [← base] using complete.1
  have reads := (X86_64.discv5_node_count.equal.memorySafety (countAuthority g) _ childEntry).2 final trace complete |>.1
  exact count_replay_granted entry childEntry base scope native reads

def fitsAccess (a : Discv5.IPFits.X86_64.Access) : Access := ⟨a.pc, a.width, a.read, a.write⟩

theorem fits_observe_linked (s : Cpu) {i : Instr} (linked : Discv5.IPFits.X86_64.LinkedInstruction i) :
    observe s i = fitsAccess (Discv5.IPFits.X86_64.observe s i) := by
  rcases linked with caller | lan | pref
  · simp only [Discv5.IPFits.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at caller
    rcases caller with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Discv5.IPLAN.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at lan
    rcases lan with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Discv5.Model.PrefixEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at pref
    rcases pref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fits_replay_exact {g : Grants} {initial child u v : Cpu}
    {events : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (childEntry : Discv5.IPFits.X86_64.Entry (fitsAuthority g) child)
    (base : child.rip = childPC initial.rip .fits)
    (run : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits) (Discv5.IPFits.X86_64.returnPC child) u events v)
    (stable : Discv5.IPFits.X86_64.stableBytes child u)
    (grants : ∀ e ∈ events, Discv5.IPFits.X86_64.Granted (fitsAuthority g) child e) :
    Replay initial.rip (continuation initial) u (events.map fitsAccess) v ∧
      Discv5.IPFits.X86_64.stableBytes child v := by
  induction run with
  | done => exact ⟨.done _, stable⟩
  | @next current final inst tail live inside fetched rest ih =>
    obtain ⟨callerImage, lanImage, prefixImage⟩ := Discv5.IPFits.X86_64.stable_images childEntry stable
    rw [base] at callerImage lanImage prefixImage
    have linked := Discv5.IPFits.X86_64.fetch_member callerImage lanImage prefixImage fetched
    obtain ⟨d, member, pc, away⟩ := fits_position entry fetched
    obtain ⟨caller, endpoint, equal, find⟩ := fits_outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some inst := by
      simp [linkedFetch, caller, endpoint, equal, find, fetched]
    have one : Discv5.IPFits.X86_64.Replay child.rip (Discv5.IPFits.X86_64.returnPC child) current
        [Discv5.IPFits.X86_64.observe current inst] (step inst current) := by
      rw [base]
      exact .next live inside fetched (.done _)
    have nextStable := (Discv5.IPFits.X86_64.Replay.granted_effect childEntry one stable (by
      intro e member
      simp only [List.mem_singleton] at member
      subst e
      exact grants _ (List.mem_cons_self ..))).1
    have later := ih nextStable (fun e member => grants e (List.mem_cons_of_mem _ member))
    refine ⟨?_, later.2⟩
    have first : Replay initial.rip (continuation initial) current [observe current inst] (step inst current) :=
      .next live away outer (.done _)
    simpa only [List.map_cons, List.singleton_append, fits_observe_linked current linked] using first.append later.1

def FitsLoansCovered (initial child : Cpu) : Prop :=
  RegionCovered (Discv5.IPFits.X86_64.callerCode child) (codeRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.lanCode child) (codeRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.prefixCode child) (codeRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.contextLoan child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.candidateLoan child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.policyLoan child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.tableLoan child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.stack child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.returnSlot child) (readRegions initial) ∧
  RegionCovered (Discv5.IPFits.X86_64.stack child) (writeRegions initial) ∧
  (Discv5.IPFits.X86_64.stack child).Disjoint (stackSlice initial 96 8)

theorem fits_event_granted {g : Grants} {initial child : Cpu}
    (scope : FitsLoansCovered initial child) (event : Discv5.IPFits.X86_64.Access)
    (grant : Discv5.IPFits.X86_64.Granted (fitsAuthority g) child event) :
    FrameGranted g initial (fitsAccess event) := by
  obtain ⟨code, lan, pref, context, candidate, policy, table, stackRead, returnRead, stackWrite, fence⟩ := scope
  refine ⟨?_, ?_, ?_⟩
  · intro j bound
    obtain ⟨spans, permits⟩ := grant.1
    have permit := (permits j bound).2
    rcases spans with caller | l | p
    · obtain ⟨r, member, sub⟩ := code
      exact ⟨r, member, sub _ (caller j bound), permit⟩
    · obtain ⟨r, member, sub⟩ := lan
      exact ⟨r, member, sub _ (l j bound), permit⟩
    · obtain ⟨r, member, sub⟩ := pref
      exact ⟨r, member, sub _ (p j bound), permit⟩
  · intro a n read j bound
    have obs : event.read = some (a,n) := read
    obtain ⟨spans, permits⟩ := grant.2.1 a n obs
    have permit := (permits j bound).2
    rcases spans j bound with c | d | p | t | s | r
    · obtain ⟨region, member, sub⟩ := context
      exact ⟨region, member, sub _ c, permit⟩
    · obtain ⟨region, member, sub⟩ := candidate
      exact ⟨region, member, sub _ d, permit⟩
    · obtain ⟨region, member, sub⟩ := policy
      exact ⟨region, member, sub _ p, permit⟩
    · obtain ⟨region, member, sub⟩ := table
      exact ⟨region, member, sub _ t, permit⟩
    · obtain ⟨region, member, sub⟩ := stackRead
      exact ⟨region, member, sub _ s, permit⟩
    · obtain ⟨region, member, sub⟩ := returnRead
      exact ⟨region, member, sub _ r, permit⟩
  · intro a n write j bound
    have obs : event.write = some (a,n) := write
    obtain ⟨span, permits⟩ := grant.2.2 a n obs
    obtain ⟨region, member, sub⟩ := stackWrite
    exact ⟨region, member, sub _ (span j bound), permits j bound, Or.inr (fence _ (span j bound))⟩

theorem fits_scope_from_regions {g : Grants} {initial subject : Cpu} (entry : Entry g initial enr)
    (regions : Discv5.IPFits.X86_64.callerCode subject = childCode initial .fits ∧
      Discv5.IPFits.X86_64.lanCode subject = lanCode initial ∧
      Discv5.IPFits.X86_64.prefixCode subject = prefixCode initial ∧
      Discv5.IPFits.X86_64.contextLoan subject = ⟨scratchBase initial + 8#64, 8⟩ ∧
      Discv5.IPFits.X86_64.candidateLoan subject = stackSlice initial 80 24 ∧
      Discv5.IPFits.X86_64.policyLoan subject = ⟨stateBase initial + 2056#64, 40⟩ ∧
      Discv5.IPFits.X86_64.tableLoan subject = tableLoan initial ∧
      Discv5.IPFits.X86_64.stack subject = stackSlice initial 192 96 ∧
      Discv5.IPFits.X86_64.returnSlot subject = stackSlice initial 96 8) :
    FitsLoansCovered initial subject := by
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have context := forward_slice (scratch initial) (entry.readValid _ scratchMember) 8 8 (by omega) (by change 8 + 8 ≤ 32; omega)
  have policy := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 2056 40 (by omega) (by change 2056 + 40 ≤ 2096; omega)
  have candidate := stack_slice_nat entry (offset := 80) (width := 24) (by omega) (by omega)
  have frame := stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)
  have ret := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  refine ⟨⟨childCode initial .fits, by simp [codeRegions], ?_⟩,
    ⟨lanCode initial, by simp [codeRegions], ?_⟩, ⟨prefixCode initial, by simp [codeRegions], ?_⟩,
    ⟨scratch initial, scratchMember, ?_⟩, ⟨stack initial, by simp [readRegions], ?_⟩,
    ⟨stateHeader initial, stateMember, ?_⟩, ⟨tableLoan initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨stack initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [writeRegions], ?_⟩, ?_⟩
  · intro p h; simpa only [regions.1] using h
  · intro p h; simpa only [regions.2.1] using h
  · intro p h; simpa only [regions.2.2.1] using h
  · intro p h
    rw [regions.2.2.2.1] at h
    exact context.2 p (by simpa [scratch] using h)
  · intro p h
    rw [regions.2.2.2.2.1] at h
    exact candidate.2 p h
  · intro p h
    rw [regions.2.2.2.2.2.1] at h
    exact policy.2 p (by simpa [stateHeader] using h)
  · intro p h; simpa only [regions.2.2.2.2.2.2.1] using h
  · intro p h
    rw [regions.2.2.2.2.2.2.2.1] at h
    exact frame.2 p h
  · intro p h
    rw [regions.2.2.2.2.2.2.2.2] at h
    exact ret.2 p h
  · intro p h
    rw [regions.2.2.2.2.2.2.2.1] at h
    exact frame.2 p h
  · rw [regions.2.2.2.2.2.2.2.1]
    exact stack_slices_separate entry (a := 192) (b := 96) (aw := 96) (bw := 8) (by omega) (by omega) (by omega)

theorem fits_scope {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    FitsLoansCovered initial (fitsCallState initial result) := by
  exact fits_scope_from_regions entry (fits_regions entry run equalDone done bucketDone)

theorem fits_completed_granted {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fitsTrace : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (complete : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fitsTrace) :
    Replay initial.rip (continuation initial) (fitsCallState initial result) (fitsTrace.map fitsAccess) last ∧
      (∀ event ∈ fitsTrace.map fitsAccess, FrameGranted g initial event) := by
  have childEntry := fits_entry entry run equalDone done bucketDone accepted
  have base := (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.2
  have native : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits)
      (Discv5.IPFits.X86_64.returnPC (fitsCallState initial result))
      (fitsCallState initial result) fitsTrace last := by simpa only [← base] using complete.1
  have grants := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry complete).1
  have exact := fits_replay_exact entry childEntry base native (fun _ _ => rfl) grants
  refine ⟨exact.1, ?_⟩
  intro event member
  obtain ⟨item, listed, rfl⟩ := List.mem_map.mp member
  exact fits_event_granted (fits_scope entry run equalDone done bucketDone) item (grants item listed)

theorem refresh_fits_completed_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fitsTrace : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (complete : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fitsTrace) :
    Replay initial.rip (continuation initial) (refreshFitsCall initial found) (fitsTrace.map fitsAccess) last ∧
      (∀ event ∈ fitsTrace.map fitsAccess, FrameGranted g initial event) := by
  have childEntry := refresh_fits_entry entry run equalDone done accepted
  have base := (refresh_fits_registers entry run equalDone done).2.2.2.2.2
  have native : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits)
      (Discv5.IPFits.X86_64.returnPC (refreshFitsCall initial found))
      (refreshFitsCall initial found) fitsTrace last := by simpa only [← base] using complete.1
  have grants := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry complete).1
  have exact := fits_replay_exact entry childEntry base native (fun _ _ => rfl) grants
  refine ⟨exact.1, ?_⟩
  intro event member
  obtain ⟨item, listed, rfl⟩ := List.mem_map.mp member
  exact fits_event_granted (fits_scope_from_regions entry (refresh_fits_regions entry run equalDone done)) item (grants item listed)

def BucketLoansCovered (initial child : Cpu) : Prop :=
  RegionCovered (Discv5.Bucket.X86_64.callerCode child) (codeRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.calleeCode child) (codeRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.localId child) (readRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.candidateId child) (readRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.stack child) (readRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.returnSlot child) (readRegions initial) ∧
  RegionCovered (Discv5.Bucket.X86_64.stack child) (writeRegions initial) ∧
  (Discv5.Bucket.X86_64.stack child).Disjoint (stackSlice initial 96 8)

theorem bucket_scope {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    BucketLoansCovered initial (bucketCallState initial found) := by
  have regions := bucket_regions entry run equalDone done
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have localPart := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 72 32 (by omega) (by change 72 + 32 ≤ 2096; omega)
  have idPart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0 + 32 ≤ 128; omega)
  have frame := stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)
  have ret := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  refine ⟨⟨childCode initial .bucket, by simp [codeRegions], ?_⟩,
    ⟨logCode initial, by simp [codeRegions], ?_⟩, ⟨stateHeader initial, stateMember, ?_⟩,
    ⟨enrInput initial, enrMember, ?_⟩, ⟨stack initial, by simp [readRegions], ?_⟩,
    ⟨stack initial, by simp [readRegions], ?_⟩, ⟨stack initial, by simp [writeRegions], ?_⟩, ?_⟩
  · intro p h; simpa only [regions.1] using h
  · intro p h; simpa only [regions.2.1] using h
  · intro p h
    rw [regions.2.2.1] at h
    exact localPart.2 p (by simpa [stateHeader] using h)
  · intro p h
    rw [regions.2.2.2.1] at h
    exact idPart.2 p (by simpa [enrInput] using h)
  · intro p h
    rw [regions.2.2.2.2.1] at h
    exact frame.2 p h
  · intro p h
    rw [regions.2.2.2.2.2] at h
    exact ret.2 p h
  · intro p h
    rw [regions.2.2.2.2.1] at h
    exact frame.2 p h
  · rw [regions.2.2.2.2.1]
    exact stack_slices_separate entry (a := 160) (b := 96) (aw := 64) (bw := 8) (by omega) (by omega) (by omega)

theorem bucket_event_granted {g : Grants} {initial child : Cpu}
    (scope : BucketLoansCovered initial child) (event : Discv5.Bucket.X86_64.Access) (width : Nat)
    (fetch : (∀ j < width, (Discv5.Bucket.X86_64.callerCode child).Contains (event.pc + BitVec.ofNat 64 j) ∧ g.exec (event.pc + BitVec.ofNat 64 j)) ∨
      (∀ j < width, (Discv5.Bucket.X86_64.calleeCode child).Contains (event.pc + BitVec.ofNat 64 j) ∧ g.exec (event.pc + BitVec.ofNat 64 j)))
    (grant : Discv5.Bucket.X86_64.Granted (bucketAuthority g) child event) :
    EventGranted g initial ⟨event.pc, width, event.read, event.write⟩ := by
  obtain ⟨caller, callee, localId, candidateId, stackRead, returnRead, stackWrite, fence⟩ := scope
  refine ⟨?_, ?_, ?_⟩
  · rcases fetch with left | right
    · obtain ⟨region, member, subset⟩ := caller
      exact ⟨region, member, fun j bound => ⟨subset _ (left j bound).1, (left j bound).2⟩⟩
    · obtain ⟨region, member, subset⟩ := callee
      exact ⟨region, member, fun j bound => ⟨subset _ (right j bound).1, (right j bound).2⟩⟩
  · intro a n read j bound
    have obs : event.read = some (a,n) := read
    obtain ⟨_, region, choice, access⟩ := grant.2.1 a n obs
    obtain ⟨inside, permit⟩ := access j bound
    rcases choice with eq | eq | eq | eq
    · obtain ⟨r, member, subset⟩ := localId
      exact ⟨r, member, subset _ (eq ▸ inside), permit⟩
    · obtain ⟨r, member, subset⟩ := candidateId
      exact ⟨r, member, subset _ (eq ▸ inside), permit⟩
    · obtain ⟨r, member, subset⟩ := stackRead
      exact ⟨r, member, subset _ (eq ▸ inside), permit⟩
    · obtain ⟨r, member, subset⟩ := returnRead
      exact ⟨r, member, subset _ (eq ▸ inside), permit⟩
  · intro a n write
    have obs : event.write = some (a,n) := write
    obtain ⟨_, access⟩ := grant.2.2 a n obs
    obtain ⟨region, member, subset⟩ := stackWrite
    exact ⟨region, member, fun j bound =>
      ⟨subset _ (access j bound).1, (access j bound).2, Or.inr (fence _ (access j bound).1)⟩⟩

theorem bucket_caller_fetched {origin current : Cpu} {i : Instr}
    (loaded : Discv5.Bucket.X86_64.ImageLoaded origin.rip current.mem)
    (fetched : Discv5.Bucket.X86_64.fetch origin.rip current = some i)
    (site : Nat × Instr) (member : site ∈ Discv5.Bucket.X86_64.callerSites)
    (pc : current.rip = origin.rip + BitVec.ofNat 64 site.1) : i = site.2 := by
  have known : ∀ site ∈ Discv5.Bucket.X86_64.callerSites,
      site.1 < Discv5.Bucket.X86_64.image.length ∧ site.1 ∈ Discv5.Bucket.X86_64.offsets ∧
      Discv5.Bucket.X86_64.decode (Discv5.Bucket.X86_64.image.drop site.1) = some site.2 := by decide +kernel
  obtain ⟨fit, memberOffset, decoded⟩ := known site member
  have delta : (current.rip - origin.rip).toNat = site.1 := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by change site.1 < 2^64; change site.1 < 50 at fit; omega)]
  unfold Discv5.Bucket.X86_64.fetch at fetched
  rw [delta, if_pos fit, if_pos memberOffset, loaded, decoded] at fetched
  exact Option.some.inj fetched.symm

theorem bucket_callee_fetched {g : Grants} {origin current : Cpu} {i : Instr}
    (entry : Discv5.Bucket.X86_64.Entry (bucketAuthority g) origin)
    (loaded : Discv5.LogDistance.X86_64.ImageLoaded (Discv5.Bucket.X86_64.target origin.rip) current.mem)
    (fetched : Discv5.Bucket.X86_64.fetch origin.rip current = some i)
    (site : Nat × Instr) (member : site ∈ Discv5.LogDistance.X86_64.instructionSites)
    (pc : current.rip = Discv5.Bucket.X86_64.target origin.rip + BitVec.ofNat 64 site.1) : i = site.2 := by
  have known : ∀ site ∈ Discv5.LogDistance.X86_64.instructionSites,
      site.1 < Discv5.LogDistance.X86_64.byteImage.length ∧
      Discv5.LogDistance.X86_64.decode (Discv5.LogDistance.X86_64.byteImage.drop site.1) = some site.2 := by decide +kernel
  obtain ⟨fit, decoded⟩ := known site member
  have inCallee : (Discv5.Bucket.X86_64.calleeCode origin).Contains current.rip := by
    rw [pc]
    exact Discv5.Bucket.X86_64.offset_in entry.calleeCodeValid fit
  have outside : ¬(current.rip - origin.rip).toNat < Discv5.Bucket.X86_64.image.length := by
    intro inside
    apply entry.separateCode current.rip inCallee
    have hit := Discv5.Bucket.X86_64.offset_in entry.callerCodeValid inside
    change (Discv5.Bucket.X86_64.callerCode origin).Contains
      (origin.rip + BitVec.ofNat 64 (current.rip - origin.rip).toNat) at hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hit
    exact hit
  have delta : (current.rip - Discv5.Bucket.X86_64.target origin.rip).toNat = site.1 := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by change site.1 < 2^64; change site.1 < 52 at fit; omega)]
  unfold Discv5.Bucket.X86_64.fetch at fetched
  rw [if_neg outside] at fetched
  unfold Discv5.LogDistance.X86_64.fetch at fetched
  rw [loaded, delta, decoded] at fetched
  exact Option.some.inj fetched.symm

def BucketInstruction (i : Instr) : Prop :=
  i ∈ Discv5.Bucket.X86_64.instructions ∨ i ∈ Discv5.LogDistance.X86_64.instructions

theorem bucket_observe_instruction (s : Cpu) {i : Instr} (member : BucketInstruction i) :
    observe s i = ⟨(Discv5.Bucket.X86_64.observe s i).pc, i.len,
      (Discv5.Bucket.X86_64.observe s i).read, (Discv5.Bucket.X86_64.observe s i).write⟩ := by
  rcases member with caller | callee
  · simp only [Discv5.Bucket.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at caller
    rcases caller with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Discv5.LogDistance.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at callee
    rcases callee with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

inductive BucketKind : Instr → Prop where
  | common {i : Instr} : Discv5.IPFits.X86_64.Kind i → BucketKind i
  | xorWord (r : GPR) (ea : Ea) (n : Nat) : BucketKind ⟨.bin .xor .q (.reg r) (.mem ea), n⟩
  | swap (r : GPR) (n : Nat) : BucketKind ⟨.bswap .q r, n⟩
  | bsr (r src : GPR) (n : Nat) : BucketKind ⟨.bitcnt .bsr .q r (.reg src), n⟩
  | cmov (cc : Cc) (r src : GPR) (n : Nat) : BucketKind ⟨.cmov cc .q r (.reg src), n⟩

theorem bucket_instruction_kind {i : Instr} (member : BucketInstruction i) : BucketKind i := by
  rcases member with caller | callee
  · simp only [Discv5.Bucket.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at caller
    rcases caller with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .common (.push _ _) | exact .common (.pop _ _) | exact .common (.call _) | exact .common (.ro (by constructor)) | exact .cmov _ _ _ _
  · simp only [Discv5.LogDistance.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at callee
    rcases callee with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .common (.ro (by constructor)) | exact .xorWord _ _ _ | exact .swap _ _ | exact .bsr _ _ _

theorem bucket_write_agree (s : Cpu) {i : Instr} (member : BucketInstruction i) :
    (Discv5.IPFits.X86_64.observe s i).write = (Discv5.Bucket.X86_64.observe s i).write := by
  rcases member with caller | callee
  · simp only [Discv5.Bucket.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at caller
    rcases caller with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Discv5.LogDistance.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at callee
    rcases callee with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem bucket_instruction_frame {s : Cpu} {i : Instr} (live : s.ms = none)
    (member : BucketInstruction i) (a : Val)
    (outside : ∀ p n, (Discv5.Bucket.X86_64.observe s i).write = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read a = s.mem.read a := by
  have kind := bucket_instruction_kind member
  cases kind with
  | common h =>
    apply Discv5.IPFits.X86_64.Kind.memEffect h s a live
    intro p n write j bound
    apply outside p n _ j bound
    simpa only [← bucket_write_agree s member] using write
  | bsr r src n => exact bitScan_memory s a r src n
  | xorWord r ea n | swap r n | cmov cc r src n =>
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
    repeat' first | rfl | split

def BucketStable (origin current : Cpu) : Prop :=
  ∀ p, ¬(Discv5.Bucket.X86_64.stack origin).Contains p → current.mem.read p = origin.mem.read p

theorem bucket_stable_images {g : Grants} {origin current : Cpu}
    (entry : Discv5.Bucket.X86_64.Entry (bucketAuthority g) origin) (stable : BucketStable origin current) :
    Discv5.Bucket.X86_64.ImageLoaded origin.rip current.mem ∧
      Discv5.LogDistance.X86_64.ImageLoaded (Discv5.Bucket.X86_64.target origin.rip) current.mem := by
  constructor
  · change Discv5.Bucket.X86_64.memoryImage origin.rip current.mem = _
    rw [← entry.callerImage]
    unfold Discv5.Bucket.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    rw [stable]
    intro hit
    exact (entry.stackSeparate _ hit).1 (Discv5.Bucket.X86_64.offset_in entry.callerCodeValid (List.mem_range.mp member))
  · change Discv5.LogDistance.X86_64.memoryImage (Discv5.Bucket.X86_64.target origin.rip) current.mem = _
    rw [← entry.calleeImage]
    unfold Discv5.LogDistance.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    rw [stable]
    intro hit
    exact (entry.stackSeparate _ hit).2.1 (Discv5.Bucket.X86_64.offset_in entry.calleeCodeValid (List.mem_range.mp member))

private def bucketLengths : List (Val × Nat) :=
  ((Discv5.Bucket.X86_64.offsets.zip Discv5.Bucket.X86_64.instructions).map
    fun (off,i) => (BitVec.ofNat 64 off,i.len)) ++
  ((Discv5.LogDistance.X86_64.offsets.zip Discv5.LogDistance.X86_64.instructions).map
    fun (off,i) => (BitVec.ofNat 64 off - 7584#64,i.len))

private def bucketWidth (delta : Val) : Nat :=
  ((bucketLengths.find? (fun pair => pair.1 == delta)).map Prod.snd).getD 0

private theorem bucket_width_caller :
    ∀ item ∈ Discv5.Bucket.X86_64.offsets.zip Discv5.Bucket.X86_64.instructions,
      bucketWidth (BitVec.ofNat 64 item.1) = item.2.len := by decide +kernel

private theorem bucket_width_callee :
    ∀ item ∈ Discv5.LogDistance.X86_64.offsets.zip Discv5.LogDistance.X86_64.instructions,
      bucketWidth (BitVec.ofNat 64 item.1 - 7584#64) = item.2.len := by decide +kernel

def bucketAccess (base : Val) (e : Discv5.Bucket.X86_64.Access) : Access :=
  ⟨e.pc, bucketWidth (e.pc-base), e.read, e.write⟩

theorem bucket_replay_granted {g : Grants} {initial origin u v : Cpu}
    {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (childEntry : Discv5.Bucket.X86_64.Entry (bucketAuthority g) origin)
    (base : origin.rip = childPC initial.rip .bucket) (scope : BucketLoansCovered initial origin)
    (run : Discv5.Bucket.X86_64.Replay origin.rip (Discv5.Bucket.X86_64.continuation origin) u trace v)
    (stable : BucketStable origin u)
    (grants : ∀ e ∈ trace, Discv5.Bucket.X86_64.Granted (bucketAuthority g) origin e) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧
      AllGranted g initial events ∧ events.length = trace.length ∧ BucketStable origin v ∧
      events = trace.map (bucketAccess origin.rip) := by
  induction run with
  | done => exact ⟨[], .done _, by simp [AllGranted], rfl, stable, rfl⟩
  | @next current final inst tail live inside fetched rest ih =>
    have grant := grants (Discv5.Bucket.X86_64.observe current inst) (List.mem_cons_self ..)
    have atPC := observe_pc current inst
    obtain ⟨callerImage, calleeImage⟩ := bucket_stable_images childEntry stable
    have classify : bucketWidth ((Discv5.Bucket.X86_64.observe current inst).pc - origin.rip) = inst.len ∧
        BucketInstruction inst ∧
        ((∀ j < inst.len, (Discv5.Bucket.X86_64.callerCode origin).Contains (current.rip + BitVec.ofNat 64 j) ∧ g.exec (current.rip + BitVec.ofNat 64 j)) ∨
         (∀ j < inst.len, (Discv5.Bucket.X86_64.calleeCode origin).Contains (current.rip + BitVec.ofNat 64 j) ∧ g.exec (current.rip + BitVec.ofNat 64 j))) := by
      rcases grant.1 with ⟨site, listed, pc, span⟩ | ⟨site, listed, pc, span⟩
      · have pc' : current.rip = origin.rip + BitVec.ofNat 64 site.1 := atPC.symm.trans pc
        have instEq := bucket_caller_fetched callerImage fetched site listed pc'
        have listedInstr : site.2 ∈ Discv5.Bucket.X86_64.instructions := by
          have zipped : (site.1, site.2) ∈ Discv5.Bucket.X86_64.offsets.zip Discv5.Bucket.X86_64.instructions := listed
          exact (List.of_mem_zip zipped).2
        refine ⟨?_, Or.inl (instEq.symm ▸ listedInstr), Or.inl ?_⟩
        · rw [pc, instEq]
          have delta : origin.rip + BitVec.ofNat 64 site.1 - origin.rip = BitVec.ofNat 64 site.1 := by bv_decide
          rw [delta]
          exact bucket_width_caller site listed
        rw [instEq, observe_pc] at span
        rw [instEq]
        exact span
      · have pc' : current.rip = Discv5.Bucket.X86_64.target origin.rip + BitVec.ofNat 64 site.1 := atPC.symm.trans pc
        have instEq := bucket_callee_fetched childEntry calleeImage fetched site listed pc'
        have listedInstr : site.2 ∈ Discv5.LogDistance.X86_64.instructions := by
          have zipped : (site.1, site.2) ∈ Discv5.LogDistance.X86_64.offsets.zip Discv5.LogDistance.X86_64.instructions := listed
          exact (List.of_mem_zip zipped).2
        refine ⟨?_, Or.inr (instEq.symm ▸ listedInstr), Or.inr ?_⟩
        · rw [pc, instEq]
          unfold Discv5.Bucket.X86_64.target
          have delta : origin.rip - 7584#64 + BitVec.ofNat 64 site.1 - origin.rip =
              BitVec.ofNat 64 site.1 - 7584#64 := relative_cancel _ _ _
          rw [delta]
          exact bucket_width_callee site listed
        rw [instEq, observe_pc] at span
        rw [instEq]
        exact span
    have eventGrant : EventGranted g initial (observe current inst) := by
      rw [bucket_observe_instruction current classify.2.1]
      apply bucket_event_granted scope _ inst.len
      · simpa only [atPC] using classify.2.2
      · exact grant
    have nextStable : BucketStable origin (step inst current) := by
      intro p away
      rw [bucket_instruction_frame live classify.2.1 p]
      · exact stable p away
      · intro a n write j bound eq
        have wr := grant.2.2 a n write
        exact away (eq ▸ (wr.2 j bound).1)
    obtain ⟨d, member, pc, away⟩ := fetched_position entry base atPC grant.1
    obtain ⟨caller, endpoint, equal, find, fits⟩ := outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some inst := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, ← base, fetched]
    obtain ⟨events, path, tailGrant, length, finalStable, exactTail⟩ := ih nextStable
      (fun e member => grants e (List.mem_cons_of_mem _ member))
    refine ⟨observe current inst :: events, .next live away outer path, ?_, by simpa using congrArg Nat.succ length, finalStable, ?_⟩
    · intro e member
      rcases List.mem_cons.mp member with eq | listed
      · exact eq ▸ eventGrant
      · exact tailGrant e listed
    · simp only [List.map_cons, exactTail, List.cons.injEq, and_true]
      rw [bucket_observe_instruction current classify.2.1]
      simp only [bucketAccess, classify.1]

theorem bucket_completed_granted {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (complete : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    ∃ parentTrace, Replay initial.rip (continuation initial) (bucketCallState initial found) parentTrace result ∧
      AllGranted g initial parentTrace ∧ parentTrace.length = trace.length ∧
      parentTrace = trace.map (bucketAccess (bucketCallState initial found).rip) := by
  have childEntry := bucket_entry entry run equalDone done
  have base := (bucket_call_registers entry run equalDone done).2.2.2
  have grants := (X86_64.discv5_bucket.equal.memorySafety (bucketAuthority g) _ _ _ childEntry complete).1
  obtain ⟨parentTrace, replay, allowed, length, _, exactTrace⟩ :=
    bucket_replay_granted entry childEntry base (bucket_scope entry run equalDone done) complete.1 (fun _ _ => rfl) grants
  exact ⟨parentTrace, replay, allowed, length, exactTrace⟩

theorem AllFrameGranted.append {g : Grants} {s : Cpu} {xs ys : List Access}
    (left : AllFrameGranted g s xs) (right : AllFrameGranted g s ys) : AllFrameGranted g s (xs ++ ys) := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact left event member
  · exact right event member

theorem AllGranted.byteGranted {g : Grants} {s : Cpu} {events : List Access}
    (h : AllGranted g s events) : AllFrameGranted g s events := by
  intro event member
  exact (h event member).byteGranted

theorem find_return_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64) :
    ∃ child final found sites childEvents trace,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites ∧
      Discv5.NodeFind.X86_64.Completed (findCallState initial final) found childEvents ∧
      Replay initial.rip (continuation initial) initial trace found ∧ AllFrameGranted g initial trace := by
  obtain ⟨child, final, sites, before, run, equalDone, path, grant⟩ := find_entry_native_granted entry accepted different
  obtain ⟨found, childEvents, complete, _, _, _, _, _⟩ := find_completed entry run equalDone
  have lifted := find_actual_exact_granted entry run equalDone complete
  exact ⟨child, final, found, sites, childEvents, before ++ childEvents.map findAccess,
    run, equalDone, complete, path.append lifted.1, grant.byteGranted.append lifted.2⟩

theorem scratch_pointer_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (scratchBase initial + 8#64,8), none⟩ := by
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have inside : ∀ j < 8, (scratch initial).Contains (scratchBase initial + 8#64 + BitVec.ofNat 64 j) := by
    intro j bound
    have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+j < 32 by omega)
    simpa [scratch, BitVec.ofNat_add, BitVec.add_assoc] using hit
  exact caller_read_granted entry site member inside

theorem bucket_prepare_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (absent : findIndex initial enr = none) :
    ∃ trace, Replay initial.rip (continuation initial) found trace (bucketArg2 initial found) ∧ AllGranted g initial trace := by
  have zero : found.regs.rax = 0#64 := (find_result_none entry run equalDone done).2 absent
  obtain ⟨before, _, _⟩ := find_result_test entry run equalDone done
  have branch := find_decision entry run equalDone done
  simp only [zero, if_pos] at branch
  have cursor : Cursor initial ⟨43, by decide⟩ (absentState initial found) := branch.2
  have regs := find_return_registers entry run equalDone done
  have mem := find_return_state entry run equalDone done
  have address : ({base := some .r15, disp := 8} : Ea).addr (absentState initial found)
      ((absentState initial found).rip + 4#64) = scratchBase initial + 8#64 := by
    simp [Ea.addr, Ea.offset, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1]
  obtain ⟨load, loaded⟩ := cursor.loadAt (j := ⟨44, by decide⟩) entry .rdi
    {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  rw [address] at load loaded
  change found.mem.readSize .q (scratchBase initial + 8#64) = stateBase initial at mem
  have mem' : (absentState initial found).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := mem
  rw [mem'] at load loaded
  change Cursor initial ⟨44, by decide⟩ (bucketArg1 initial found) at loaded
  have bx : (bucketArg1 initial found).regs.get .rbx = enrBase initial := by
    simpa [bucketArg1, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  obtain ⟨move, next⟩ := loaded.moveAt (j := ⟨45, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  rw [bx] at move next
  change Cursor initial ⟨45, by decide⟩ (bucketArg2 initial found) at next
  refine ⟨_, ((before.append branch.1).append load).append move, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · simpa using pure_list_granted entry [⟨27, by decide⟩, ⟨28, by decide⟩]
      · simpa using pure_list_granted entry [⟨29, by decide⟩]
    · intro item member
      simp only [List.mem_singleton] at member
      subst item
      exact scratch_pointer_granted entry ⟨43, by decide⟩
  · simpa using pure_list_granted entry [⟨44, by decide⟩]

theorem bucket_call_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (absent : findIndex initial enr = none) :
    EventGranted g initial (observe (bucketArg2 initial found) (instructionAt ⟨45, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨45, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := bucket_prepare entry run equalDone done absent
  have pc := cursor.pc
  have sp : (bucketArg2 initial found).regs.rsp = initial.regs.rsp - 88#64 := by
    change found.regs.rsp = _
    exact (find_result_frame entry run equalDone done).2.1
  change EventGranted g initial ⟨(bucketArg2 initial found).rip,5,none,
    some ((bucketArg2 initial found).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem bucket_return_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64)
    (absent : findIndex initial enr = none) :
    ∃ child final found result sites childEvents bucketEvents trace,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites ∧
      Discv5.NodeFind.X86_64.Completed (findCallState initial final) found childEvents ∧
      Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result bucketEvents ∧
      Replay initial.rip (continuation initial) initial trace result ∧ AllFrameGranted g initial trace := by
  obtain ⟨child, final, found, sites, childEvents, before, run, equalDone, done, path, grant⟩ :=
    find_return_native_granted entry accepted different
  obtain ⟨_, setup, setupGrant⟩ := bucket_prepare_granted entry run equalDone done absent
  have call := native_bucket_call entry run equalDone done absent
  obtain ⟨result, bucketEvents, _, complete, _, _, _, _, _, _, _, _⟩ := native_bucket_completed entry run equalDone done
  obtain ⟨bucketTrace, bucketPath, bucketGrant, _, _⟩ := bucket_completed_granted entry run equalDone done complete
  refine ⟨child, final, found, result, sites, childEvents, bucketEvents, _, run, equalDone, done, complete,
    ((path.append setup).append call).append bucketPath, ?_⟩
  apply AllFrameGranted.append
  · apply AllFrameGranted.append
    · exact grant.append setupGrant.byteGranted
    · intro event member
      simp only [List.mem_singleton] at member
      subst event
      exact (bucket_call_granted entry run equalDone done absent).byteGranted
  · exact bucketGrant.byteGranted

theorem fits_prepare_granted {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    ∃ path, Replay initial.rip (continuation initial) result path (fitsArg5 initial result) ∧ AllGranted g initial path := by
  have start := bucket_return_cursor entry run equalDone done bucketDone
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨47, by decide⟩) entry .r13 .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨47, by decide⟩ (fitsArg1 initial result) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨48, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨48, by decide⟩ (fitsArg2 initial result) at bc
  obtain ⟨c, cc⟩ := bc.moveAt (j := ⟨49, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨49, by decide⟩ (fitsArg3 initial result) at cc
  obtain ⟨d, dc⟩ := cc.moveAt (j := ⟨50, by decide⟩) entry .rdx .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨50, by decide⟩ (fitsArg4 initial result) at dc
  obtain ⟨e, _⟩ := dc.zeroAt (j := ⟨51, by decide⟩) entry .rcx 2 (by decide +kernel) (by decide +kernel)
  refine ⟨_, (((a.append b).append c).append d).append e, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · simpa using pure_list_granted entry [⟨46, by decide⟩]
        · simpa using pure_list_granted entry [⟨47, by decide⟩]
      · simpa using pure_list_granted entry [⟨48, by decide⟩]
    · simpa using pure_list_granted entry [⟨49, by decide⟩]
  · simpa using pure_list_granted entry [⟨50, by decide⟩]

theorem fits_call_granted {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    EventGranted g initial (observe (fitsArg5 initial result) (instructionAt ⟨51, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨51, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := fits_prepare entry run equalDone done bucketDone
  have pc := cursor.pc
  have sp : (fitsArg5 initial result).regs.rsp = initial.regs.rsp - 88#64 := by
    change result.regs.rsp = _
    exact (bucket_result_frame entry run equalDone done bucketDone).2.2.1
  change EventGranted g initial ⟨(fitsArg5 initial result).rip,5,none,
    some ((fitsArg5 initial result).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem fits_return_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64)
    (absent : findIndex initial enr = none) :
    ∃ child final found result last sites childEvents bucketEvents fitsTrace trace,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites ∧
      Discv5.NodeFind.X86_64.Completed (findCallState initial final) found childEvents ∧
      Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result bucketEvents ∧
      Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fitsTrace ∧
      Replay initial.rip (continuation initial) initial trace last ∧ AllFrameGranted g initial trace := by
  obtain ⟨child, final, found, result, sites, childEvents, bucketEvents, before, run, equalDone, done, bucketDone, path, grant⟩ :=
    bucket_return_native_granted entry accepted different absent
  obtain ⟨_, setup, setupGrant⟩ := fits_prepare_granted entry run equalDone done bucketDone
  have call := native_fits_call entry run equalDone done bucketDone
  obtain ⟨last, fitsTrace, complete, _, _, _, _, _, _, _⟩ := fits_completed entry run equalDone done bucketDone accepted
  obtain ⟨fitsPath, fitsGrant⟩ := fits_completed_granted entry run equalDone done bucketDone accepted complete
  refine ⟨child, final, found, result, last, sites, childEvents, bucketEvents, fitsTrace, _, run, equalDone, done, bucketDone,
    complete, ((path.append setup).append call).append fitsPath, ?_⟩
  apply AllFrameGranted.append
  · apply AllFrameGranted.append
    · exact grant.append setupGrant.byteGranted
    · intro event member
      simp only [List.mem_singleton] at member
      subst event
      exact (fits_call_granted entry run equalDone done bucketDone).byteGranted
  · exact fitsGrant

theorem retain_finish_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨109, by decide⟩ s)
    (stack : s.regs.rsp = initial.regs.rsp - 88#64)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ events finished, Replay initial.rip (continuation initial) s events finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial events := by
  have release := release_frame entry cursor
  let adjusted := releaseFrame s (sitePC initial.rip ⟨110, by decide⟩)
  have sp : adjusted.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 40#64 = _
    rw [stack]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    bv_decide
  have zero : afterPop initial adjusted 0 = adjusted := by
    change {adjusted with regs := {adjusted.regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have endPath := finish entry release.2.live release.2.image saved link
  change Replay initial.rip (continuation initial) (afterPop initial adjusted 0) _ (finishState initial adjusted) at endPath
  rw [zero] at endPath
  refine ⟨_, _, release.1.append endPath, rfl, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨109, by decide⟩]
  · apply AllGranted.append (pop_trace_granted entry (by omega))
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact return_event_granted entry

theorem admission_denied_tail_granted {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished path, Replay initial.rip (continuation initial) last path finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial path := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [denied, if_pos] at branch
  let s := (fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    have away := above_disjoint entry hp
    exact fits_result_above entry run equalDone done bucketDone accepted fitsDone away.1 away.2.1 away.2.2
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  obtain ⟨tail, finished, execution, rip, grants⟩ := retain_finish_granted entry branch.2 sp saved.1 saved.2
  refine ⟨finished, _, (test.append branch.1).append execution, rip, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · simpa using pure_list_granted entry [⟨52, by decide⟩]
    · simpa using pure_list_granted entry [⟨53, by decide⟩]
  · exact grants

theorem count_prepare_granted {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64) :
    ∃ path, Replay initial.rip (continuation initial) last path (countArg3 initial last) ∧ AllGranted g initial path := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [admitted, if_false] at branch
  have start := branch.2
  change Cursor initial ⟨54, by decide⟩ (admittedState initial last) at start
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨55, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨55, by decide⟩ (countArg1 initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨56, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨56, by decide⟩ (countArg2 initial last) at bc
  obtain ⟨c, _⟩ := bc.immAt (j := ⟨57, by decide⟩) entry .rdx 1 5 (by decide +kernel) (by decide +kernel)
  refine ⟨_, (((test.append branch.1).append a).append b).append c, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · simpa using pure_list_granted entry [⟨52, by decide⟩]
        · simpa using pure_list_granted entry [⟨53, by decide⟩]
      · simpa using pure_list_granted entry [⟨54, by decide⟩]
    · simpa using pure_list_granted entry [⟨55, by decide⟩]
  · simpa using pure_list_granted entry [⟨56, by decide⟩]

theorem count_call_granted {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64) :
    EventGranted g initial (observe (countArg3 initial last) (instructionAt ⟨57, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨57, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := count_prepare entry run equalDone done bucketDone accepted fitsDone admitted
  have pc := cursor.pc
  have sp : (countArg3 initial last).regs.rsp = initial.regs.rsp - 88#64 := by
    change last.regs.rsp = _
    exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  change EventGranted g initial ⟨(countArg3 initial last).rip,5,none,
    some ((countArg3 initial last).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem count_return_tail_granted {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64)
    (countDone : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct) :
    ∃ path, Replay initial.rip (continuation initial) last path counted ∧ AllGranted g initial path := by
  obtain ⟨_, setup, setupGrant⟩ := count_prepare_granted entry run equalDone done bucketDone accepted fitsDone admitted
  have call := native_count_call entry run equalDone done bucketDone accepted fitsDone admitted
  have childEntry := count_entry entry run equalDone done bucketDone accepted fitsDone
  have base := (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.2
  have scope := count_scope entry (count_regions entry run equalDone done bucketDone accepted fitsDone)
  obtain ⟨_, childRun, childGrant, _⟩ := count_completed_granted entry childEntry base scope countDone
  refine ⟨_, (setup.append call).append childRun, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact count_call_granted entry run equalDone done bucketDone accepted fitsDone admitted
  · exact childGrant

theorem count_compare_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (countCompared initial counted) ∧
      Cursor initial ⟨60, by decide⟩ (countCompared initial counted) ∧ AllGranted g initial path := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨59, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨59, by decide⟩ (countSaved initial counted) at saved
  have effect : step (instructionAt ⟨59, by decide⟩) (countSaved initial counted) = countCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 16), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 16 saved.live, saved.pc, site_add _ ⟨59, by decide⟩ ⟨60, by decide⟩ 4#64 (by decide +kernel)]
    simp [countCompared, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (countSaved initial counted) (instructionAt ⟨59, by decide⟩) = event initial.rip ⟨59, by decide⟩ := by
    change (⟨(countSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨60, by decide⟩ (countCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  refine ⟨_, move.append path, cursor, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨58, by decide⟩]
  · simpa using pure_list_granted entry [⟨59, by decide⟩]

theorem count_second_prepare_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (full : ¬counted.regs.rax.toNat < 16) :
    ∃ path, Replay initial.rip (continuation initial) counted path (countSecondArg3 initial counted) ∧
      Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) ∧ AllGranted g initial path := by
  obtain ⟨_, prior, compare, grant⟩ := count_compare_granted entry start
  obtain ⟨_, _, _, flag, _⟩ := start.countCompare entry
  have edge := compare.branchAt (j := ⟨63, by decide⟩) entry .ae 8 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, full]) (by decide +kernel)
  have edgeCursor : Cursor initial ⟨63, by decide⟩ (fullBucketState initial counted) := edge.2
  obtain ⟨a, ac⟩ := edgeCursor.moveAt (j := ⟨64, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨64, by decide⟩ (countSecondArg1 initial counted) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨65, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨65, by decide⟩ (countSecondArg2 initial counted) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨66, by decide⟩) entry .rdx 2 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) at cc
  refine ⟨_, (((prior.append edge.1).append a).append b).append c, cc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append grant
        simpa using pure_list_granted entry [⟨60, by decide⟩]
      · simpa using pure_list_granted entry [⟨63, by decide⟩]
    · simpa using pure_list_granted entry [⟨64, by decide⟩]
  · simpa using pure_list_granted entry [⟨65, by decide⟩]

theorem count_second_call_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted))
    (stackEq : counted.regs.rsp = initial.regs.rsp - 88#64) :
    EventGranted g initial (observe (countSecondArg3 initial counted) (instructionAt ⟨66, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨66, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (countSecondArg3 initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
    change counted.regs.rsp = _
    exact stackEq
  change EventGranted g initial ⟨(countSecondArg3 initial counted).rip,5,none,
    some ((countSecondArg3 initial counted).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem count_second_return_granted {g : Grants} {initial counted second : Cpu}
    {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (start : Cursor initial ⟨58, by decide⟩ counted)
    (full : ¬counted.regs.rax.toNat < 16) (stackEq : counted.regs.rsp = initial.regs.rsp - 88#64)
    (childEntry : Discv5.Requirements.NodeCount.X86_64.Entry (countAuthority g) (countSecondCallState initial counted))
    (base : (countSecondCallState initial counted).rip = childPC initial.rip .count)
    (scope : CountLoansCovered initial (countSecondCallState initial counted))
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second ct) :
    ∃ path, Replay initial.rip (continuation initial) counted path second ∧ AllGranted g initial path := by
  obtain ⟨_, setup, cursor, setupGrant⟩ := count_second_prepare_granted entry start full
  have call := cursor.nativeSecondCountCall entry
  obtain ⟨_, childRun, childGrant, _⟩ := count_completed_granted entry childEntry base scope complete
  refine ⟨_, (setup.append call).append childRun, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact count_second_call_granted entry cursor stackEq
  · exact childGrant

theorem slot_test_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    ∃ path, Replay initial.rip (continuation initial) ready path (slotTested initial ready) ∧
      Cursor initial ⟨74, by decide⟩ (slotTested initial ready) ∧ AllGranted g initial path := by
  obtain ⟨a, ac⟩ := start.zeroAt (j := ⟨73, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨73, by decide⟩ (slotZeroed initial ready) at ac
  obtain ⟨b, bc, _⟩ := ac.testRegisterAt (j := ⟨74, by decide⟩) entry .r12 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨74, by decide⟩ (slotTested initial ready) at bc
  refine ⟨_, a.append b, bc, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨72, by decide⟩]
  · simpa using pure_list_granted entry [⟨73, by decide⟩]

theorem slot_decision_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    ∃ path, Replay initial.rip (continuation initial) ready path
      ((slotTested initial ready).setRip (sitePC initial.rip (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩))) ∧
      Cursor initial (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩)
        ((slotTested initial ready).setRip (sitePC initial.rip (if ready.regs.r12 = 0#64 then ⟨109, by decide⟩ else ⟨75, by decide⟩))) ∧
      AllGranted g initial path := by
  obtain ⟨_, prior, cursor, grants⟩ := slot_test_granted entry start
  obtain ⟨_, _, _, flag, _, _, _⟩ := start.slotTest entry
  by_cases zero : ready.regs.r12 = 0#64
  · simp only [zero, if_pos]
    have edge := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 164 true 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = true; rw [flag]; simp [zero]) (by decide +kernel)
    refine ⟨_, prior.append edge.1, edge.2, grants.append ?_⟩
    simpa using pure_list_granted entry [⟨74, by decide⟩]
  · simp only [zero, if_false]
    have edge := cursor.branchAt (j := ⟨75, by decide⟩) entry .e 164 false 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = false; rw [flag]; simp [zero]) (by decide +kernel)
    refine ⟨_, prior.append edge.1, edge.2, grants.append ?_⟩
    simpa using pure_list_granted entry [⟨74, by decide⟩]

theorem zero_prepare_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) (nonzero : ready.regs.r12 ≠ 0#64) :
    ∃ path, Replay initial.rip (continuation initial) ready path (zeroArg2 initial ready) ∧
      Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) ∧ AllGranted g initial path := by
  obtain ⟨_, prior, cursor, grants⟩ := slot_decision_granted entry start
  simp only [nonzero, if_false] at prior cursor
  change Cursor initial ⟨75, by decide⟩ (selectedSlotState initial ready) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨76, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨76, by decide⟩ (zeroArg1 initial ready) at ac
  obtain ⟨b, bc⟩ := ac.immAt (j := ⟨77, by decide⟩) entry .rsi 448 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) at bc
  refine ⟨_, (prior.append a).append b, bc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append grants
    simpa using pure_list_granted entry [⟨75, by decide⟩]
  · simpa using pure_list_granted entry [⟨76, by decide⟩]

theorem zero_call_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready))
    (stackEq : ready.regs.rsp = initial.regs.rsp - 88#64) :
    EventGranted g initial (observe (zeroArg2 initial ready) (instructionAt ⟨77, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨77, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (zeroArg2 initial ready).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _
    exact stackEq
  change EventGranted g initial ⟨(zeroArg2 initial ready).rip,5,none,
    some ((zeroArg2 initial ready).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem zero_return_granted {g : Grants} {initial ready final : Cpu}
    {trace : List Discv5.Zero.X86_64.Observation} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨72, by decide⟩ ready)
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace) :
    ∃ path, Replay initial.rip (continuation initial) ready path final ∧ AllGranted g initial path := by
  obtain ⟨i, fit, slot⟩ := facts.slot
  have nonzero : ready.regs.r12 ≠ 0#64 := slot ▸ find_slot_nonzero entry fit
  obtain ⟨_, setup, setupCursor, setupGrant⟩ := zero_prepare_granted entry cursor nonzero
  have call := setupCursor.nativeZeroCall entry
  have child := zero_actual_granted entry facts complete
  refine ⟨_, (setup.append call).append child.1, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact zero_call_granted entry setupCursor facts.stackPointer
  · exact child.2

theorem copy2_prepare_granted {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨92, by decide⟩ out) :
    ∃ events, Replay initial.rip (continuation initial) out events (copy2Arg3 initial out) ∧
      Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) ∧ AllGranted g initial events := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨93, by decide⟩) entry .rdi .r12 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨93, by decide⟩ (copy2Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨94, by decide⟩) entry .rsi .rbx 32 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨94, by decide⟩ (copy2Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨95, by decide⟩) entry .rdx 33 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) at cc
  refine ⟨_, (a.append b).append c, cc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · simpa using pure_list_granted entry [⟨92, by decide⟩]
    · simpa using pure_list_granted entry [⟨93, by decide⟩]
  · simpa using pure_list_granted entry [⟨94, by decide⟩]


theorem copy3_prepare_granted {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨96, by decide⟩ out) :
    ∃ events, Replay initial.rip (continuation initial) out events (copy3Arg3 initial out) ∧
      Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) ∧ AllGranted g initial events := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨97, by decide⟩) entry .rdi .r12 72 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨97, by decide⟩ (copy3Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨98, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨98, by decide⟩ (copy3Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨99, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) at cc
  refine ⟨_, (a.append b).append c, cc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · simpa using pure_list_granted entry [⟨96, by decide⟩]
    · simpa using pure_list_granted entry [⟨97, by decide⟩]
  · simpa using pure_list_granted entry [⟨98, by decide⟩]


theorem copy2_call_granted {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out))
    (stackEq : out.regs.rsp = initial.regs.rsp - 88#64) :
    EventGranted g initial (observe (copy2Arg3 initial out) (instructionAt ⟨95, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨95, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (copy2Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _
    exact stackEq
  change EventGranted g initial ⟨(copy2Arg3 initial out).rip,5,none,
    some ((copy2Arg3 initial out).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem copy3_call_granted {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out))
    (stackEq : out.regs.rsp = initial.regs.rsp - 88#64) :
    EventGranted g initial (observe (copy3Arg3 initial out) (instructionAt ⟨99, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨99, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (copy3Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _
    exact stackEq
  change EventGranted g initial ⟨(copy3Arg3 initial out).rip,5,none,
    some ((copy3Arg3 initial out).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem copy4_prepare_granted {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s)) :
    ∃ events, Replay initial.rip (continuation initial) (fieldLoad3 initial ready s) events (copy4Arg initial ready s) ∧
      Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) ∧ AllGranted g initial events := by
  obtain ⟨a, ac⟩ := cursor.addRegistersAt (j := ⟨106, by decide⟩) entry .rsi .rbp (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨106, by decide⟩ (copy4Offset initial ready s) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨107, by decide⟩) entry .rdi .r12 144 8 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) at bc
  refine ⟨_, a.append b, bc, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨105, by decide⟩]
  · simpa using pure_list_granted entry [⟨106, by decide⟩]


theorem copy4_call_granted {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready out))
    (stackEq : out.regs.rsp = initial.regs.rsp - 88#64) :
    EventGranted g initial (observe (copy4Arg initial ready out) (instructionAt ⟨107, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨107, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (copy4Arg initial ready out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _
    exact stackEq
  change EventGranted g initial ⟨(copy4Arg initial ready out).rip,5,none,
    some ((copy4Arg initial ready out).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem first_ready_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (small : counted.regs.rax.toNat < 16) :
    ∃ path, Replay initial.rip (continuation initial) counted path (firstReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (firstReady initial counted) ∧ AllGranted g initial path := by
  obtain ⟨_, prior, compare, grant⟩ := count_compare_granted entry start
  obtain ⟨_, _, _, flag, _⟩ := start.countCompare entry
  have edge := compare.branchAt (j := ⟨61, by decide⟩) entry .ae 8 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
  have cursor : Cursor initial ⟨61, by decide⟩ (availableFirst initial counted) := edge.2
  obtain ⟨setType, typed⟩ := cursor.immAt (j := ⟨62, by decide⟩) entry .r14 1 6
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨62, by decide⟩ (firstTyped initial counted) at typed
  obtain ⟨jump, ready⟩ := typed.jumpAt (j := ⟨72, by decide⟩) entry 34 (by decide +kernel) (by decide +kernel)
  refine ⟨_, ((prior.append edge.1).append setType).append jump, ready, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append grant
      simpa using pure_list_granted entry [⟨60, by decide⟩]
    · simpa using pure_list_granted entry [⟨61, by decide⟩]
  · simpa using pure_list_granted entry [⟨62, by decide⟩]

theorem null_slot_granted {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (cursor : Cursor initial ⟨72, by decide⟩ ready) (empty : ready.regs.r12 = 0#64)
    (sp : ready.regs.rsp = initial.regs.rsp - 88#64)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished trace, Replay initial.rip (continuation initial) ready trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  obtain ⟨_, path, endCursor, grants⟩ := slot_decision_granted entry cursor
  simp only [empty, if_pos] at path endCursor
  let s := (slotTested initial ready).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have saved := saved_from_above entry run (s := s) prior
  have stack : s.regs.rsp = initial.regs.rsp - 88#64 := sp
  obtain ⟨tail, finished, execution, rip, tailGrant⟩ := retain_finish_granted entry endCursor stack saved.1 saved.2
  exact ⟨finished, _, path.append execution, rip, grants.append tailGrant⟩

theorem slot_write_granted {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (site : Site) (off width : Nat) (bound : off + width ≤ 448) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len, none,
      some (ready.regs.r12 + BitVec.ofNat 64 off,width)⟩ := by
  apply caller_write_granted entry site (region := tableLoan initial) (by simp [writeRegions])
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slot_byte_in_table entry facts (by omega : off + j < 448)

theorem slot_metadata_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) :
    ∃ events, Replay initial.rip (continuation initial) final events (slotBucketWrite initial ready final) ∧
      Cursor initial ⟨80, by decide⟩ (slotBucketWrite initial ready final) ∧ AllGranted g initial events := by
  have cursor := zero_return_cursor entry facts complete live
  have addr1 : ({base := some .r12, disp := 104} : Ea).addr final (final.rip+5#64) = ready.regs.r12 + 104#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slot]
  obtain ⟨a, ac⟩ := cursor.byteStoreAt (j := ⟨79, by decide⟩) entry .r14
    {base := some .r12, disp := 104} (ready.regs.r12 + 104#64) 5
    (by decide +kernel) rfl addr1 (by decide +kernel) (by simpa using slot_byte_outside entry facts (off:=104) (by decide))
  change Cursor initial ⟨79, by decide⟩ (slotMarkerWrite initial ready final) at ac
  have addr2 : ({base := some .r12, disp := 105} : Ea).addr (slotMarkerWrite initial ready final)
      ((slotMarkerWrite initial ready final).rip+5#64) = ready.regs.r12 + 105#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotMarkerWrite, byteStore, slot]
  obtain ⟨b, bc⟩ := ac.byteStoreAt (j := ⟨80, by decide⟩) entry .r13
    {base := some .r12, disp := 105} (ready.regs.r12 + 105#64) 5
    (by decide +kernel) rfl addr2 (by decide +kernel) (by simpa using slot_byte_outside entry facts (off:=105) (by decide))
  refine ⟨_, a.append b, bc, ?_⟩
  apply AllGranted.append
  · intro item member
    simp only [List.mem_singleton] at member
    subst item
    simpa using slot_write_granted entry facts ⟨78, by decide⟩ 104 1 (by decide)
  · intro item member
    simp only [List.mem_singleton] at member
    subst item
    simpa using slot_write_granted entry facts ⟨79, by decide⟩ 105 1 (by decide)



theorem scratch_time_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (scratchBase initial + 24#64,8), none⟩ := by
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have inside : ∀ j < 8, (scratch initial).Contains (scratchBase initial + 24#64 + BitVec.ofNat 64 j) := by
    intro j bound
    have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 24+j < 32 by omega)
    simpa [scratch, BitVec.ofNat_add, BitVec.add_assoc] using hit
  exact caller_read_granted entry site member inside

set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem slot_time_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12) (base : final.regs.r15 = scratchBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (slotFreshWrite initial ready final) ∧
      Cursor initial ⟨83, by decide⟩ (slotFreshWrite initial ready final) ∧ AllGranted g initial events := by
  obtain ⟨events, path, cursor, count⟩ := slot_metadata_granted entry facts complete live slot
  obtain ⟨load, lc⟩ := cursor.loadAt (j := ⟨81, by decide⟩) entry .rax {base := some .r15, disp := 24} 4
    (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .r15, disp := 24} : Ea).addr (slotBucketWrite initial ready final)
      ((slotBucketWrite initial ready final).rip + 4#64) = (slotBucketWrite initial ready final).regs.r15 + 24#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load lc
  change Cursor initial ⟨81, by decide⟩ (slotTimeLoad initial ready final) at lc
  have at120 : ({base := some .r12, disp := 120} : Ea).addr (slotTimeLoad initial ready final)
      ((slotTimeLoad initial ready final).rip + 5#64) = ready.regs.r12 + 120#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, slot]
  obtain ⟨a, ac⟩ := lc.wordStoreAt (j := ⟨82, by decide⟩) entry .rax
    {base := some .r12, disp := 120} (ready.regs.r12 + 120#64) 5
    (by decide +kernel) rfl at120 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=120) (by decide))
  change Cursor initial ⟨82, by decide⟩ (slotTimeWrite initial ready final) at ac
  have at128 : ({base := some .r12, disp := 128} : Ea).addr (slotTimeWrite initial ready final)
      ((slotTimeWrite initial ready final).rip + 8#64) = ready.regs.r12 + 128#64 := by
    simp [Ea.addr, Ea.offset, Regs.get, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite,
      wordStore, byteStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, slot]
  obtain ⟨b, bc⟩ := ac.wordStoreAt (j := ⟨83, by decide⟩) entry .rax
    {base := some .r12, disp := 128} (ready.regs.r12 + 128#64) 8
    (by decide +kernel) rfl at128 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=128) (by decide))
  have base' : (slotBucketWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotBucketWrite, slotMarkerWrite, byteStore, Cpu.setRip] using base
  have loadGrant : EventGranted g initial ⟨sitePC initial.rip ⟨80, by decide⟩, 4,
      some ((slotBucketWrite initial ready final).regs.r15 + 24#64,8), none⟩ := by
    rw [base']
    exact scratch_time_granted entry ⟨80, by decide⟩
  refine ⟨_, ((path.append load).append a).append b, bc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append count
      intro item member
      simp only [List.mem_singleton] at member
      subst item
      exact loadGrant
    · intro item member
      simp only [List.mem_singleton] at member
      subst item
      simpa using slot_write_granted entry facts ⟨81, by decide⟩ 120 8 (by decide)
  · intro item member
    simp only [List.mem_singleton] at member
    subst item
    simpa using slot_write_granted entry facts ⟨82, by decide⟩ 128 8 (by decide)


theorem timer_read_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (stateBase initial + 168#64,8), none⟩ := by
  have member : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have inside : ∀ j < 8, (stateHeader initial).Contains (stateBase initial + 168#64 + BitVec.ofNat 64 j) := by
    intro j bound
    have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 168+j < 2096 by omega)
    simpa [stateHeader, BitVec.ofNat_add, BitVec.add_assoc] using hit
  exact caller_read_granted entry site member inside

theorem timer_write_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      none, some (stateBase initial + 168#64,8)⟩ := by
  have member : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
  apply caller_write_granted entry site member
  intro j bound
  exact Discv5.Bucket.X86_64.offset_in (entry.writeValid _ member) bound

set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem timer_compare_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial)
    (context : (timerContext initial ready final).regs.rcx = stateBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (timerCompared initial ready final) ∧
      Cursor initial ⟨85, by decide⟩ (timerCompared initial ready final) ∧
      (timerCompared initial ready final).flags.zf =
        ((timerContext initial ready final).mem.readSize .q ((timerContext initial ready final).regs.rcx + 168#64) == 0#64) ∧ AllGranted g initial events := by
  obtain ⟨events, path, cursor, count⟩ := slot_time_granted entry facts complete live slot base
  obtain ⟨load, lc⟩ := cursor.loadAt (j := ⟨84, by decide⟩) entry .rcx {base := some .r15, disp := 8} 4
    (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .r15, disp := 8} : Ea).addr (slotFreshWrite initial ready final)
      ((slotFreshWrite initial ready final).rip + 4#64) = (slotFreshWrite initial ready final).regs.r15 + 8#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load lc
  change Cursor initial ⟨84, by decide⟩ (timerContext initial ready final) at lc
  let t := timerContext initial ready final
  let a := t.regs.rcx + 168#64
  have effective : ({base := some .rcx, disp := 168} : Ea).addr t (t.rip+8#64) = a := by simp [a, Ea.addr, Ea.offset, Regs.get]
  have effect : step (instructionAt ⟨84, by decide⟩) t = timerCompared initial ready final := by
    change step ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 168}) (.imm 0), 8⟩ t = _
    rw [step_cmp_mem_imm .q _ 0 lc.live rfl, effective, lc.pc, site_add _ ⟨84, by decide⟩ ⟨85, by decide⟩ 8#64 (by decide +kernel)]
    simp [timerCompared, t, a, Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  have obs : observe t (instructionAt ⟨84, by decide⟩) = ⟨sitePC initial.rip ⟨84, by decide⟩,8,some (a,8),none⟩ := by
    change (⟨t.rip,8,some (({base := some .rcx, disp := 168} : Ea).addr t (t.rip+8#64),8),none⟩ : Access) = _
    rw [effective, lc.pc]
  have compare := lc.instruction entry effect obs
  have base' : (slotFreshWrite initial ready final).regs.r15 = scratchBase initial := by
    simpa [slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite,
      wordStore, byteStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set] using base
  have loadGrant : EventGranted g initial ⟨sitePC initial.rip ⟨83, by decide⟩,4,
      some ((slotFreshWrite initial ready final).regs.r15 + 8#64,8),none⟩ := by
    rw [base']
    exact scratch_pointer_granted entry ⟨83, by decide⟩
  have compareGrant : EventGranted g initial ⟨sitePC initial.rip ⟨84, by decide⟩,8,some (a,8),none⟩ := by
    change EventGranted g initial ⟨_,_,some ((timerContext initial ready final).regs.rcx + 168#64,8),none⟩
    rw [context]
    exact timer_read_granted entry ⟨84, by decide⟩
  refine ⟨_, (path.append load).append compare, ⟨rfl, lc.live, lc.image⟩, ?_, ?_⟩
  · have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [timerCompared, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, mask]
  · apply AllGranted.append
    · apply AllGranted.append count
      intro item member
      simp only [List.mem_singleton] at member
      subst item
      exact loadGrant
    · intro item member
      simp only [List.mem_singleton] at member
      subst item
      exact compareGrant


theorem timer_ready_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial)
    (context : (timerContext initial ready final).regs.rcx = stateBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (timerReady initial ready final) ∧
      Cursor initial ⟨88, by decide⟩ (timerReady initial ready final) ∧ AllGranted g initial events := by
  obtain ⟨events, path, cursor, flag, grants⟩ := timer_compare_granted entry facts complete live slot base context
  by_cases zero : currentTimer initial ready final = 0#64
  · have edge := cursor.branchAt (j := ⟨86, by decide⟩) entry .ne 13 false 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = false; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    have branchCursor : Cursor initial ⟨86, by decide⟩ (timerZeroBranch initial ready final) := edge.2
    obtain ⟨add, ac⟩ := branchCursor.addAt (j := ⟨87, by decide⟩) entry .rax 1000 6
      (by decide +kernel) (by decide +kernel)
    change Cursor initial ⟨87, by decide⟩ (timerIncrement initial ready final) at ac
    have address : ({base := some .rcx, disp := 168} : Ea).addr (timerIncrement initial ready final)
        ((timerIncrement initial ready final).rip + 7#64) = stateBase initial + 168#64 := by
      simp [Ea.addr, Ea.offset, Regs.get, timerIncrement, timerZeroBranch, timerCompared,
        addRegister, Cpu.setRip, Regs.set, context]
    obtain ⟨write, wc⟩ := ac.wordStoreAt (j := ⟨88, by decide⟩) entry .rax
      {base := some .rcx, disp := 168} (stateBase initial + 168#64) 7
      (by decide +kernel) rfl address (by decide +kernel) (refresh_word_outside entry)
    refine ⟨((events ++ [event initial.rip ⟨85, by decide⟩]) ++ [event initial.rip ⟨86, by decide⟩]) ++ [⟨sitePC initial.rip ⟨87, by decide⟩,7,none,some (stateBase initial + 168#64,8)⟩], ?_, ?_, ?_⟩
    · simpa [timerReady, zero] using ((path.append edge.1).append add).append write
    · simpa [timerReady, zero] using wc
    · apply AllGranted.append
      · apply AllGranted.append
        · apply AllGranted.append grants
          simpa using pure_list_granted entry [⟨85, by decide⟩]
        · simpa using pure_list_granted entry [⟨86, by decide⟩]
      · intro item member
        simp only [List.mem_singleton] at member
        subst item
        exact timer_write_granted entry ⟨87, by decide⟩
  · have edge := cursor.branchAt (j := ⟨88, by decide⟩) entry .ne 13 true 2 (by decide +kernel)
      (by change (!(timerCompared initial ready final).flags.zf) = true; rw [flag]; simp [currentTimer] at zero; simp [zero]) (by decide +kernel)
    refine ⟨events ++ [event initial.rip ⟨85, by decide⟩], ?_, ?_, grants.append ?_⟩
    · simpa [timerReady, zero] using path.append edge.1
    · simpa [timerReady, zero] using edge.2
    · simpa using pure_list_granted entry [⟨85, by decide⟩]

theorem copy1_prepare_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (copy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) ∧ AllGranted g initial events := by
  obtain ⟨events, path, cursor, count⟩ := timer_ready_granted entry facts complete live slot base
    (timer_context_pointer entry facts complete base)
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (copy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (copy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) at cc
  refine ⟨_, ((path.append a).append b).append c, cc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append count
      simpa using pure_list_granted entry [⟨88, by decide⟩]
    · simpa using pure_list_granted entry [⟨89, by decide⟩]
  · simpa using pure_list_granted entry [⟨90, by decide⟩]


theorem copy1_call_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final))
    (facts : Copy1Ready initial ready final) :
    EventGranted g initial (observe (copy1Arg3 initial ready final) (instructionAt ⟨91, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨91, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (copy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change (timerReady initial ready final).regs.rsp = _
    exact facts.stackPointer
  change EventGranted g initial ⟨(copy1Arg3 initial ready final).rip,5,none,
    some ((copy1Arg3 initial ready final).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem copy2_return_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (cursor : Cursor initial ⟨92, by decide⟩ prior)
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial prior) final trace) :
    ∃ path, Replay initial.rip (continuation initial) prior path final ∧ AllGranted g initial path := by
  obtain ⟨_, setup, setupCursor, setupGrant⟩ := copy2_prepare_granted entry cursor
  have call := native_copy2_call entry setupCursor
  have child := copy2_actual_granted entry zeroFacts facts complete
  refine ⟨_, (setup.append call).append child.1, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact copy2_call_granted entry setupCursor facts.stackPointer
  · exact child.2

theorem copy3_return_granted {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (cursor : Cursor initial ⟨96, by decide⟩ prior)
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial prior) final trace) :
    ∃ path, Replay initial.rip (continuation initial) prior path final ∧ AllGranted g initial path := by
  obtain ⟨_, setup, setupCursor, setupGrant⟩ := copy3_prepare_granted entry cursor
  have call := native_copy3_call entry setupCursor
  have child := copy3_actual_granted entry zeroFacts facts complete
  refine ⟨_, (setup.append call).append child.1, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact copy3_call_granted entry setupCursor facts.stackPointer
  · exact child.2

theorem copy1_return_granted {g : Grants} {initial ready prior final : Cpu}
    {zt : List Discv5.Zero.X86_64.Observation} {ct : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (zeroDone : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) prior zt)
    (live : prior.ms = none) (slot : prior.regs.r12 = ready.regs.r12)
    (base : prior.regs.r15 = scratchBase initial) (facts : Copy1Ready initial ready prior)
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready prior) final ct) :
    ∃ path, Replay initial.rip (continuation initial) prior path final ∧ AllGranted g initial path := by
  obtain ⟨_, setup, setupCursor, setupGrant⟩ := copy1_prepare_granted entry zeroFacts zeroDone live slot base
  have call := native_copy1_call entry setupCursor
  have child := copy1_actual_granted entry zeroFacts facts complete
  refine ⟨_, (setup.append call).append child.1, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append setupGrant
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact copy1_call_granted entry setupCursor facts
  · exact child.2

theorem enr_word_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (enrBase initial + 72#64,8), none⟩ := by
  have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
  apply caller_read_granted entry site member
  intro j bound
  have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 72+j < 128 by omega)
  simpa [enrInput, BitVec.ofNat_add, BitVec.add_assoc] using hit

theorem record_word_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (site : Site)
    (off : Nat) (fit : off + 8 ≤ 24) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (recordBase initial + BitVec.ofNat 64 off,8), none⟩ := by
  have member : recordHeader initial ∈ readRegions initial := by simp [readRegions]
  apply caller_read_granted entry site member
  intro j bound
  have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show off+j < 24 by omega)
  simpa [recordHeader, BitVec.ofNat_add, BitVec.add_assoc] using hit

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem install_fields_granted {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨100, by decide⟩ s)
    (slot : s.regs.r12 = ready.regs.r12) (source : s.regs.rbx = enrBase initial)
    (record : s.regs.rbp = recordBase initial) :
    ∃ events, Replay initial.rip (continuation initial) s events (fieldLoad3 initial ready s) ∧
      Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) ∧ AllGranted g initial events := by
  obtain ⟨a, ac⟩ := cursor.loadAt (j := ⟨101, by decide⟩) entry .rax (relative .rbx 72) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨101, by decide⟩ (fieldLoad1 initial s) at ac
  have addr1 : (relative .r12 112).addr (fieldLoad1 initial s) ((fieldLoad1 initial s).rip + 5#64) = ready.regs.r12 + 112#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad1, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨b, bc⟩ := ac.wordStoreAt (j := ⟨102, by decide⟩) entry .rax (relative .r12 112) (ready.regs.r12 + 112#64) 5
    (by decide +kernel) rfl addr1 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=112) (by decide))
  change Cursor initial ⟨102, by decide⟩ (fieldStore1 initial ready s) at bc
  obtain ⟨c, cc⟩ := bc.loadAt (j := ⟨103, by decide⟩) entry .rdx (relative .rbp 16) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨103, by decide⟩ (fieldLoad2 initial ready s) at cc
  have addr2 : (relative .r12 136).addr (fieldLoad2 initial ready s) ((fieldLoad2 initial ready s).rip + 8#64) = ready.regs.r12 + 136#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨d, dc⟩ := cc.wordStoreAt (j := ⟨104, by decide⟩) entry .rdx (relative .r12 136) (ready.regs.r12 + 136#64) 8
    (by decide +kernel) rfl addr2 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=136) (by decide))
  change Cursor initial ⟨104, by decide⟩ (fieldStore2 initial ready s) at dc
  obtain ⟨e, ec⟩ := dc.loadAt (j := ⟨105, by decide⟩) entry .rsi (relative .rbp 8) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) at ec
  have read1 : EventGranted g initial ⟨sitePC initial.rip ⟨100, by decide⟩,4,
      some ((relative .rbx 72).addr s (s.rip + 4#64),8),none⟩ := by
    simpa [relative, Ea.addr, Ea.offset, Regs.get, source] using enr_word_granted entry ⟨100, by decide⟩
  have read2 : EventGranted g initial ⟨sitePC initial.rip ⟨102, by decide⟩,4,
      some ((relative .rbp 16).addr (fieldStore1 initial ready s) ((fieldStore1 initial ready s).rip + 4#64),8),none⟩ := by
    simpa [relative, Ea.addr, Ea.offset, Regs.get, fieldStore1, fieldLoad1, wordStore, movePC,
      Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, record] using record_word_granted entry ⟨102, by decide⟩ 16 (by decide)
  have read3 : EventGranted g initial ⟨sitePC initial.rip ⟨104, by decide⟩,4,
      some ((relative .rbp 8).addr (fieldStore2 initial ready s) ((fieldStore2 initial ready s).rip + 4#64),8),none⟩ := by
    simpa [relative, Ea.addr, Ea.offset, Regs.get, fieldStore2, fieldLoad2, fieldStore1, fieldLoad1,
      wordStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, record] using record_word_granted entry ⟨104, by decide⟩ 8 (by decide)
  refine ⟨_, ((((a.append b).append c).append d).append e), ec, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append
        · intro item member; simp only [List.mem_singleton] at member; subst item; exact read1
        · intro item member; simp only [List.mem_singleton] at member; subst item
          simpa using slot_write_granted entry facts ⟨101, by decide⟩ 112 8 (by decide)
      · intro item member; simp only [List.mem_singleton] at member; subst item; exact read2
    · intro item member; simp only [List.mem_singleton] at member; subst item
      simpa using slot_write_granted entry facts ⟨103, by decide⟩ 136 8 (by decide)
  · intro item member; simp only [List.mem_singleton] at member; subst item; exact read3


theorem install_finish_granted {g : Grants} {initial result : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨108, by decide⟩ result)
    (stackEq : result.regs.rsp = initial.regs.rsp - 88#64)
    (saved : ∀ i < 6, result.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : result.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ events finished, Replay initial.rip (continuation initial) result events finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial events := by
  obtain ⟨move, mc⟩ := cursor.moveAt (j := ⟨109, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨109, by decide⟩ (installReturn initial result) at mc
  have stack' : (installReturn initial result).regs.rsp = initial.regs.rsp - 88#64 := stackEq
  have saved' : ∀ i < 6, (installReturn initial result).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := saved
  have link' : (installReturn initial result).mem.readSize .q initial.regs.rsp = continuation initial := link
  obtain ⟨_, finished, tail, rip, grants⟩ := retain_finish_granted entry mc stack' saved' link'
  refine ⟨_, finished, move.append tail, rip, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨108, by decide⟩]
  · exact grants

theorem native_install_granted {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨72, by decide⟩ ready)
    (base : ready.regs.r15 = scratchBase initial) (source : ready.regs.rbx = enrBase initial)
    (record : ready.regs.rbp = recordBase initial)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished trace, Replay initial.rip (continuation initial) ready trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  obtain ⟨zero, zeroTrace, zeroDone, _, _, alive, stack, slot12, _, _, reg15, regbx, regrbp, df, _⟩ := zero_completed entry facts
  obtain ⟨_, zeroRun, zeroGrant⟩ := zero_return_granted entry facts cursor zeroDone
  have zeroSource : zero.regs.rbx = enrBase initial := regbx.trans source
  have zeroRecord : zero.regs.rbp = recordBase initial := regrbp.trans record
  have zeroScratch : zero.regs.r15 = scratchBase initial := reg15.trans base
  have facts1 := copy1_ready entry facts zeroDone slot12 zeroSource stack df alive
  obtain ⟨one, trace1, steps1, done1, run1, copyLength1, _, live1, _, _⟩ := copy1_completed entry facts facts1
  obtain ⟨_, run1', grant1⟩ := copy1_return_granted entry facts zeroDone alive slot12 zeroScratch facts1 done1
  have next1 := copy1_return_cursor entry facts facts1 done1 live1
  have facts2 := copy2_ready entry facts facts1 done1 live1
  have record1 := copy1_record entry facts facts1 done1 zeroRecord
  obtain ⟨two, trace2, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry facts facts2
  obtain ⟨_, run2', grant2⟩ := copy2_return_granted entry facts facts2 next1 done2
  have next2 := copy2_return_cursor entry facts facts2 done2 live2
  have facts3 := copy3_ready entry facts facts2 done2 live2
  have record2 := copy2_record entry facts facts2 done2 record1
  obtain ⟨three, trace3, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry facts facts3
  obtain ⟨_, run3', grant3⟩ := copy3_return_granted entry facts facts3 next2 done3
  have next3 := copy3_return_cursor entry facts facts3 done3 live3
  have facts4 := copy4_ready entry facts facts3 done3 live3
  have record3 := copy3_record entry facts facts3 done3 record2
  obtain ⟨_, fields, cursor4, fieldsGrant⟩ := install_fields_granted entry facts next3 facts4.slot facts4.source record3
  obtain ⟨_, setup4, cursor5, setupGrant⟩ := copy4_prepare_granted entry cursor4
  have call4 := native_copy4_call entry cursor5
  obtain ⟨four, trace4, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry facts facts4 record3
  have child4 := copy4_actual_granted entry facts facts4 record3 done4
  have next4 := copy4_return_cursor entry facts facts4 record3 done4 live4
  have saved := install_saved entry run facts facts1 facts2 facts3 facts4 record3 zeroDone done1 done2 done3 done4 prior
  have sp := (copy4_registers entry facts facts4 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ (copy4_entry entry facts facts4 record3) done4
  have fourthStack : four.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨_, finished, exit, rip, exitGrant⟩ := install_finish_granted entry next4 fourthStack saved.1 saved.2
  have callGrant : AllGranted g initial [observe (copy4Arg initial ready three) (instructionAt ⟨107, by decide⟩)] := by
    intro item member
    simp only [List.mem_singleton] at member
    subst item
    exact copy4_call_granted entry cursor5 facts4.stackPointer
  refine ⟨finished, _, (((((((zeroRun.append run1').append run2').append run3').append fields).append setup4).append call4).append child4.1).append exit, rip, ?_⟩
  exact (((((((zeroGrant.append grant1).append grant2).append grant3).append fieldsGrant).append setupGrant).append callGrant).append child4.2).append exitGrant

theorem first_selection_granted {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1)
    (small : counted.regs.rax.toNat < 16) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial path := by
  have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
  obtain ⟨_, path, cursor, grants⟩ := first_ready_granted entry start small
  obtain ⟨_, _, _, slot, _, _⟩ := start.firstReady entry small
  have prior : ∀ p, AboveFrame initial p → (firstReady initial counted).mem.read p = child.mem.read p := by
    intro p hp
    exact first_ready_above entry run equalDone done bucketDone accepted fitsDone mem hp
  by_cases empty : counted.regs.rdx = 0#64
  · have isEmpty : (firstReady initial counted).regs.r12 = 0#64 := slot.trans empty
    have stack : (firstReady initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
      simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
        Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using sp
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := null_slot_granted entry run cursor isEmpty stack prior
    exact ⟨finished, _, path.append tail, rip, grants.append tailGrant⟩
  · have facts := first_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem value empty
    have base := first_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete
    have source := first_ready_enr entry run equalDone done bucketDone accepted fitsDone complete
    have record := first_ready_record entry run equalDone done bucketDone accepted fitsDone complete
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := native_install_granted entry run facts cursor base source record prior
    exact ⟨finished, _, path.append tail, rip, grants.append tailGrant⟩

theorem second_count_compare_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (secondCountCompared initial counted) ∧
      Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) ∧ AllGranted g initial path := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨68, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨68, by decide⟩ (secondCountSaved initial counted) at saved
  have effect : step (instructionAt ⟨68, by decide⟩) (secondCountSaved initial counted) = secondCountCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 10 saved.live, saved.pc, site_add _ ⟨68, by decide⟩ ⟨69, by decide⟩ 4#64 (by decide +kernel)]
    simp [secondCountCompared, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (secondCountSaved initial counted) (instructionAt ⟨68, by decide⟩) = event initial.rip ⟨68, by decide⟩ := by
    change (⟨(secondCountSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  refine ⟨_, move.append path, cursor, ?_⟩
  apply AllGranted.append
  · simpa using pure_list_granted entry [⟨67, by decide⟩]
  · simpa using pure_list_granted entry [⟨68, by decide⟩]


set_option linter.unusedSimpArgs false in
theorem replacement_ready_granted {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (replacementReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (replacementReady initial counted) ∧ AllGranted g initial path := by
  obtain ⟨events, prior, compare, grant⟩ := second_count_compare_granted entry start
  obtain ⟨_, _, _, flag, _⟩ := start.secondCountCompare entry
  by_cases small : counted.regs.rax.toNat < 10
  · have edge := compare.branchAt (j := ⟨71, by decide⟩) entry .b 3 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    have cursor : Cursor initial ⟨71, by decide⟩ (replacementChoice initial counted) := by
      simpa [replacementChoice, small] using edge.2
    obtain ⟨step, next⟩ := cursor.immAt (j := ⟨72, by decide⟩) entry .r14 2 6
      (by decide +kernel) (by decide +kernel)
    simp only [replacementChoice, small, if_pos] at step
    refine ⟨(events ++ [event initial.rip ⟨69, by decide⟩]) ++ [event initial.rip ⟨71, by decide⟩], ?_, next, ?_⟩
    · simpa [replacementReady, replacementChoice, small] using (prior.append edge.1).append step
    · exact (grant.append (by simpa using pure_list_granted entry [⟨69, by decide⟩])).append
        (by simpa using pure_list_granted entry [⟨71, by decide⟩])
  · have edge := compare.branchAt (j := ⟨70, by decide⟩) entry .b 3 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    obtain ⟨move, moved⟩ := edge.2.moveAt (j := ⟨71, by decide⟩) entry .r12 .rcx 3
      (by decide +kernel) (by decide +kernel)
    have rcx : ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩)).regs.get .rcx = counted.regs.rcx := by
      simp [secondCountCompared, secondCountSaved, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q]
    rw [rcx] at move moved
    have cursor : Cursor initial ⟨71, by decide⟩ (replacementChoice initial counted) := by
      simpa [replacementChoice, small] using moved
    obtain ⟨step, next⟩ := cursor.immAt (j := ⟨72, by decide⟩) entry .r14 2 6
      (by decide +kernel) (by decide +kernel)
    simp only [replacementChoice, small, if_false] at step
    refine ⟨((events ++ [event initial.rip ⟨69, by decide⟩]) ++ [event initial.rip ⟨70, by decide⟩]) ++ [event initial.rip ⟨71, by decide⟩], ?_, next, ?_⟩
    · simpa [replacementReady, replacementChoice, small] using ((prior.append edge.1).append move).append step
    · exact ((grant.append (by simpa using pure_list_granted entry [⟨69, by decide⟩])).append
        (by simpa using pure_list_granted entry [⟨70, by decide⟩])).append
        (by simpa using pure_list_granted entry [⟨71, by decide⟩])

theorem replacement_selection_granted {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct st : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (alive : counted.ms = none)
    (mem : counted.mem = (countCallState initial last).mem)
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st)
    (pc : second.rip = sitePC initial.rip ⟨67, by decide⟩) (secondLive : second.ms = none)
    (secondSp : second.regs.rsp = initial.regs.rsp - 88#64) (secondMem : second.mem = (countSecondCallState initial counted).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues second = expectedCount initial result.regs.rax 2) :
    ∃ finished path, Replay initial.rip (continuation initial) second path finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial path := by
  have start := count_second_return_cursor entry run equalDone done bucketDone accepted fitsDone sp mem second pc secondLive secondMem
  obtain ⟨_, path, cursor, grants⟩ := replacement_ready_granted entry start
  have prior : ∀ p, AboveFrame initial p → (replacementReady initial second).mem.read p = child.mem.read p := by
    intro p hp
    exact replacement_ready_above entry run equalDone done bucketDone accepted fitsDone sp mem secondMem hp
  by_cases empty : (replacementReady initial second).regs.r12 = 0#64
  · have stack : (replacementReady initial second).regs.rsp = initial.regs.rsp - 88#64 := by
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved, movePC,
          Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using secondSp
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := null_slot_granted entry run cursor empty stack prior
    exact ⟨finished, _, path.append tail, rip, grants.append tailGrant⟩
  · have facts := replacement_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
        completeSecond secondSp secondLive secondMem value empty
    have base := replacement_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have source := replacement_ready_enr entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have record := replacement_ready_record entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := native_install_granted entry run facts cursor base source record prior
    exact ⟨finished, _, path.append tail, rip, grants.append tailGrant⟩


theorem count_selection_granted {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial path := by
  by_cases small : counted.regs.rax.toNat < 16
  · exact first_selection_granted entry run equalDone done bucketDone accepted fitsDone complete pc alive sp mem value small
  · have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
    obtain ⟨second, st, completeSecond, childBound, valueSecond, pcSecond, aliveSecond, spSecond, memSecond⟩ :=
      count_second_completed entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    have pcEntry := (count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.2.1
    have childEntry := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    have scope := count_scope entry (count_second_regions entry run equalDone done bucketDone accepted fitsDone complete sp mem)
    obtain ⟨_, native, nativeGrant⟩ := count_second_return_granted entry start small sp childEntry pcEntry scope completeSecond
    have ref := valueSecond.trans (count_second_result entry run equalDone done bucketDone accepted fitsDone complete sp alive mem)
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := replacement_selection_granted entry run equalDone done bucketDone
      accepted fitsDone complete sp alive mem completeSecond pcSecond aliveSecond spSecond memSecond ref
    exact ⟨finished, _, native.append tail, rip, nativeGrant.append tailGrant⟩


theorem absent_native_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64)
    (absent : findIndex initial enr = none) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ AllFrameGranted g initial trace := by
  obtain ⟨child, final, found, result, last, sites, childEvents, bucketEvents, fitsTrace, before,
    run, equalDone, done, bucketDone, fitsDone, path, grants⟩ := fits_return_native_granted entry accepted different absent
  by_cases denied : last.regs.rax = 0#64
  · obtain ⟨finished, _, tail, rip, tailGrant⟩ := admission_denied_tail_granted entry run equalDone done bucketDone accepted fitsDone denied
    exact ⟨finished, _, path.append tail, rip, grants.append tailGrant.byteGranted⟩
  · obtain ⟨counted, ct, complete, childBound, value, pc, alive, sp, mem⟩ := count_completed entry run equalDone done bucketDone accepted fitsDone
    obtain ⟨_, countPath, countGrant⟩ := count_return_tail_granted entry run equalDone done bucketDone accepted fitsDone denied complete
    have ref := value.trans (count_result entry run equalDone done bucketDone accepted fitsDone)
    obtain ⟨finished, _, tail, rip, tailGrant⟩ := count_selection_granted entry run equalDone done bucketDone
      accepted fitsDone complete pc alive sp mem ref
    exact ⟨finished, _, (path.append countPath).append tail, rip, (grants.append countGrant.byteGranted).append tailGrant.byteGranted⟩

theorem selected_read_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (site : Site) (i off width : Nat) (fit : i < 442) (bound : off + width ≤ 448) :
    EventGranted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (slotAddress (view initial) i + BitVec.ofNat 64 off,width), none⟩ := by
  have member : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have within := forward_slice (tableLoan initial) (entry.readValid _ member) (448*i) 448 (by omega)
    (by change 448*i + 448 ≤ 442*448; omega)
  have region : (⟨slotAddress (view initial) i,448⟩ : Region).Valid ∧
      ∀ p, (⟨slotAddress (view initial) i,448⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    simpa [slotAddress, view, Discv5.Reference.NodeCount.slotAddress, tableLoan,
      Discv5.Reference.NodeCount.slotSize] using within
  apply caller_read_granted entry site member
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region.2 _ (Discv5.Bucket.X86_64.offset_in region.1 (by omega : off+j < 448))

set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem known_compare_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i) :
    ∃ trace, Replay initial.rip (continuation initial) found trace (knownCompared initial found) ∧
      Cursor initial ⟨32, by decide⟩ (knownCompared initial found) ∧ AllGranted g initial trace := by
  obtain ⟨before, _, _⟩ := find_result_test entry run equalDone done
  have branch := find_decision entry run equalDone done
  simp only [present, if_false] at branch
  have cursor : Cursor initial ⟨30, by decide⟩ (knownState initial found) := branch.2
  obtain ⟨load, loaded⟩ := cursor.loadAt (j := ⟨31, by decide⟩) entry .rcx
    {base := some .rbx, disp := 72} 4 (by decide +kernel) rfl (by decide +kernel)
  have address : ({base := some .rbx, disp := 72} : Ea).addr (knownState initial found)
      ((knownState initial found).rip + 4#64) = (knownState initial found).regs.rbx + 72#64 := by
    simp [Ea.addr, Ea.offset, Regs.get]
  rw [address] at load loaded
  change Cursor initial ⟨31, by decide⟩ (knownLoaded initial found) at loaded
  let s := knownLoaded initial found
  have live : s.ms = none := loaded.live
  have pc : s.rip = sitePC initial.rip ⟨31, by decide⟩ := loaded.pc
  have native : step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r12, disp := 112}), 5⟩ s =
      {s with
        flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.r12 + 112#64)) s.flags
        rip := s.rip + 5#64} := by
    simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.offset, Regs.get]
  have effect : step (instructionAt ⟨31, by decide⟩) s = knownCompared initial found := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r12, disp := 112}), 5⟩ s = _
    rw [native, loaded.pc, site_add _ ⟨31, by decide⟩ ⟨32, by decide⟩ 5#64 (by decide +kernel)]
    rfl
  have obs : observe s (instructionAt ⟨31, by decide⟩) =
      ⟨sitePC initial.rip ⟨31, by decide⟩, 5, some (s.regs.r12 + 112#64, 8), none⟩ := by
    change (⟨s.rip, 5, some (({base := some .r12, disp := 112} : Ea).addr s (s.rip + 5#64), 8), none⟩ : Access) = _
    simp [Ea.addr, Ea.offset, Regs.get, pc]
  have compared := loaded.instruction entry effect obs
  have regs := find_return_registers entry run equalDone done
  have foundSlot := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have bx : (knownState initial found).regs.rbx = enrBase initial := by
    simpa [knownState, findResultTest, findResultMove, testRegister, movePC, Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  have slot : s.regs.r12 = slotAddress (view initial) i := by
    simpa [s, knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using foundSlot
  have loadGrant : EventGranted g initial ⟨sitePC initial.rip ⟨30, by decide⟩,4,
      some ((knownState initial found).regs.rbx + 72#64,8),none⟩ := by
    rw [bx]
    exact enr_word_granted entry ⟨30, by decide⟩
  have cmpGrant : EventGranted g initial ⟨sitePC initial.rip ⟨31, by decide⟩,5,
      some (s.regs.r12 + 112#64,8),none⟩ := by
    rw [slot]
    exact selected_read_granted entry ⟨31, by decide⟩ i 112 8 fit (by decide)
  refine ⟨_, ((before.append branch.1).append load).append compared, ⟨rfl, loaded.live, loaded.image⟩, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · simpa using pure_list_granted entry [⟨27, by decide⟩, ⟨28, by decide⟩]
      · simpa using pure_list_granted entry [⟨29, by decide⟩]
    · intro item member; simp only [List.mem_singleton] at member; subst item; exact loadGrant
  · intro item member; simp only [List.mem_singleton] at member; subst item; exact cmpGrant


theorem known_decision_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i) :
    let s := knownCompared initial found
    let keep := (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
    if keep then
      ∃ trace, Replay initial.rip (continuation initial) found trace (s.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
        Cursor initial ⟨109, by decide⟩ (s.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧ AllGranted g initial trace
    else
      ∃ trace, Replay initial.rip (continuation initial) found trace (s.setRip (sitePC initial.rip ⟨33, by decide⟩)) ∧
        Cursor initial ⟨33, by decide⟩ (s.setRip (sitePC initial.rip ⟨33, by decide⟩)) ∧ AllGranted g initial trace := by
  obtain ⟨trace, before, cursor, count⟩ := known_compare_granted entry run equalDone done present selected
  dsimp only
  by_cases keep : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
  · simp only [keep, if_true]
    have test : Cc.be.eval (knownCompared initial found).flags = true := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .be 322 true 6
      (by decide +kernel) test (by decide +kernel)
    refine ⟨_, before.append path, finish, count.append ?_⟩
    simpa using pure_list_granted entry [⟨32, by decide⟩]
  · simp only [keep, if_false]
    have test : Cc.be.eval (knownCompared initial found).flags = false := by rw [known_branch_test]; simp [keep]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨33, by decide⟩) entry .be 322 false 6
      (by decide +kernel) test (by decide +kernel)
    refine ⟨_, before.append path, finish, count.append ?_⟩
    simpa using pure_list_granted entry [⟨32, by decide⟩]


set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem refresh_prepare_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    ∃ path, Replay initial.rip (continuation initial) found path (refreshArg4 initial found) ∧
      Cursor initial ⟨37, by decide⟩ (refreshArg4 initial found) ∧ AllGranted g initial path := by
  have branch := known_decision_granted entry run equalDone done present selected
  dsimp only at branch
  simp only [newer, if_false] at branch
  obtain ⟨before, path, cursor, pathLength⟩ := branch
  change Cursor initial ⟨33, by decide⟩ (refreshStart initial found) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨34, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨34, by decide⟩ (refreshArg1 initial found) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨35, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨35, by decide⟩ (refreshArg2 initial found) at bc
  let s := refreshArg2 initial found
  have effect : step (instructionAt ⟨35, by decide⟩) s = refreshArg3 initial found := by
    change step ⟨.movx .zero .d .b .rdx (.mem {base := some .r12, disp := 105}), 6⟩ s = _
    have live : s.ms = none := bc.live
    have pc : s.rip = sitePC initial.rip ⟨35, by decide⟩ := bc.pc
    rw [step_movx_memsrc .zero .d .b .rdx _ live rfl, pc,
      site_add _ ⟨35, by decide⟩ ⟨36, by decide⟩ 6#64 (by decide +kernel)]
    simp [refreshArg3, movePC, Ea.addr, Ea.offset, Cpu.readMem, Mem.readSize, Mem.readN,
      Value.writeView, Value.zext, Value.trunc, Size.mask, Regs.get, BitVec.zeroExtend]
    change s.regs.set .rdx ((s.mem.read (s.regs.r12 + 105#64)).setWidth 64 &&& 255#64 &&& 4294967295#64) =
      s.regs.set .rdx ((s.mem.read (s.regs.r12 + 105#64)).setWidth 64) ∧ _
    constructor
    · congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have bound := (s.mem.read (s.regs.r12 + 105#64)).isLt
      have wide : (s.mem.read (s.regs.r12 + 105#64)).toNat < 2^64 := by omega
      rw [Nat.mod_eq_of_lt wide]
      have mask8 : 255 % 2^64 = 2^8-1 := by decide
      have mask32 : 4294967295 % 2^64 = 2^32-1 := by decide
      rw [mask8, mask32, Nat.and_two_pow_sub_one_of_lt_two_pow bound]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have observation : observe s (instructionAt ⟨35, by decide⟩) =
      ⟨sitePC initial.rip ⟨35, by decide⟩, 6, some (s.regs.r12 + 105#64, 1), none⟩ := by
    change (⟨s.rip, 6, some (({base := some .r12, disp := 105} : Ea).addr s (s.rip+6#64), 1), none⟩ : Access) = _
    have pc : s.rip = sitePC initial.rip ⟨35, by decide⟩ := bc.pc
    simp [Ea.addr, Ea.offset, Regs.get, pc]
  have c := bc.instruction entry effect observation
  have cc : Cursor initial ⟨36, by decide⟩ (refreshArg3 initial found) := ⟨rfl, bc.live, bc.image⟩
  obtain ⟨d, dc⟩ := cc.moveAt (j := ⟨37, by decide⟩) entry .rcx .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨37, by decide⟩ (refreshArg4 initial found) at dc
  have foundSlot := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have slot : s.regs.r12 = slotAddress (view initial) i := by
    simpa [s, refreshArg2, refreshArg1, refreshStart, knownCompared, knownLoaded, knownState,
      findResultTest, findResultMove, testRegister, movePC, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q] using foundSlot
  have read : EventGranted g initial ⟨sitePC initial.rip ⟨35, by decide⟩,6,some (s.regs.r12 + 105#64,1),none⟩ := by
    rw [slot]
    exact selected_read_granted entry ⟨35, by decide⟩ i 105 1 fit (by decide)
  refine ⟨_, (((path.append a).append b).append c).append d, dc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · apply AllGranted.append
      · apply AllGranted.append pathLength
        simpa using pure_list_granted entry [⟨33, by decide⟩]
      · simpa using pure_list_granted entry [⟨34, by decide⟩]
    · intro item member; simp only [List.mem_singleton] at member; subst item; exact read
  · simpa using pure_list_granted entry [⟨36, by decide⟩]


theorem known_retained_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (older : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  have branch := known_decision_granted entry run equalDone done present selected
  dsimp only at branch
  simp only [older, if_true] at branch
  obtain ⟨_, path, cursor, grants⟩ := branch
  let s := (knownCompared initial found).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact found_above entry run equalDone done hp
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (find_result_frame entry run equalDone done).2.1
  obtain ⟨_, finished, execution, rip, tailGrant⟩ := retain_finish_granted entry cursor sp saved.1 saved.2
  exact ⟨finished, _, path.append execution, rip, grants.append tailGrant⟩

theorem refresh_fits_call_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64) (selected : findIndex initial enr = some i)
    (newer : ¬ (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    EventGranted g initial (observe (refreshArg4 initial found) (instructionAt ⟨37, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨37, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  obtain ⟨_, _, cursor, _⟩ := refresh_prepare_granted entry run equalDone done present selected newer
  have pc := cursor.pc
  have sp : (refreshArg4 initial found).regs.rsp = initial.regs.rsp - 88#64 := by
    change found.regs.rsp = _
    exact (find_result_frame entry run equalDone done).2.1
  change EventGranted g initial ⟨(refreshArg4 initial found).rip,5,none,
    some ((refreshArg4 initial found).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem refresh_result_test_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    ∃ trace, Replay initial.rip (continuation initial) last trace (refreshResultTest initial last) ∧
      Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) ∧
      (refreshResultTest initial last).flags.zf = (last.regs.rax == 0#64) ∧ AllGranted g initial trace := by
  have start := refresh_return_cursor entry run equalDone done accepted fitsDone
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨39, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨39, by decide⟩ (refreshResultMove initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨40, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨40, by decide⟩ (refreshResultSlot initial last) at bc
  obtain ⟨c, cc, flag⟩ := bc.testRegisterAt (j := ⟨41, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) at cc
  refine ⟨_, (a.append b).append c, cc, ?_, ?_⟩
  · simpa [refreshResultSlot, refreshResultMove, movePC, Regs.get, Regs.set] using flag
  · apply AllGranted.append
    · apply AllGranted.append
      · simpa using pure_list_granted entry [⟨38, by decide⟩]
      · simpa using pure_list_granted entry [⟨39, by decide⟩]
    · simpa using pure_list_granted entry [⟨40, by decide⟩]

theorem refresh_result_decision_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    let tested := refreshResultTest initial last
    if last.regs.rax = 0#64 then
      ∃ trace, Replay initial.rip (continuation initial) last trace (tested.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
        Cursor initial ⟨109, by decide⟩ (tested.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧ AllGranted g initial trace
    else
      ∃ trace, Replay initial.rip (continuation initial) last trace (tested.setRip (sitePC initial.rip ⟨42, by decide⟩)) ∧
        Cursor initial ⟨42, by decide⟩ (tested.setRip (sitePC initial.rip ⟨42, by decide⟩)) ∧ AllGranted g initial trace := by
  obtain ⟨_, before, cursor, flag, count⟩ := refresh_result_test_granted entry run equalDone done accepted fitsDone
  dsimp only
  by_cases zero : last.regs.rax = 0#64
  · simp only [zero, if_pos]
    have test : Cc.e.eval (refreshResultTest initial last).flags = true := by
      change (refreshResultTest initial last).flags.zf = true
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 287 true 6
      (by decide +kernel) test (by decide +kernel)
    refine ⟨_, before.append path, finish, count.append ?_⟩
    simpa using pure_list_granted entry [⟨41, by decide⟩]
  · simp only [zero, if_false]
    have test : Cc.e.eval (refreshResultTest initial last).flags = false := by
      change (refreshResultTest initial last).flags.zf = false
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨42, by decide⟩) entry .e 287 false 6
      (by decide +kernel) test (by decide +kernel)
    refine ⟨_, before.append path, finish, count.append ?_⟩
    simpa using pure_list_granted entry [⟨41, by decide⟩]


theorem refresh_enter_copy_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (allowed : last.regs.rax ≠ 0#64) :
    ∃ trace, Replay initial.rip (continuation initial) last trace
      ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧
      Cursor initial ⟨88, by decide⟩ ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧ AllGranted g initial trace := by
  have branch := refresh_result_decision_granted entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [allowed, if_false] at branch
  obtain ⟨before, path, cursor, count⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨42, by decide⟩)
  have effect : step (instructionAt ⟨42, by decide⟩) s = s.setRip (sitePC initial.rip ⟨88, by decide⟩) := by
    change step ⟨.jmp (.rel 185), 5⟩ s = _
    have edge : s.rip + 5#64 + (185 : Address) = sitePC initial.rip ⟨88, by decide⟩ := by
      rw [cursor.pc, BitVec.add_assoc, site_add _ ⟨42, by decide⟩ ⟨88, by decide⟩ (5#64 + (185 : Address)) (by decide +kernel)]
    have live : s.ms = none := cursor.live
    have can : canonical (s.rip + 5#64 + (185 : Address)) = true := by
      rw [edge]; exact site_canonical entry _
    rw [step_jmp_rel 185 live can, edge]
    rfl
  have obs : observe s (instructionAt ⟨42, by decide⟩) = event initial.rip ⟨42, by decide⟩ := by
    change (⟨s.rip, 5, none, none⟩ : Access) = _
    unfold event
    rw [cursor.pc]
    rfl
  have jump := cursor.instruction entry effect obs
  have finish : Cursor initial ⟨88, by decide⟩ (s.setRip (sitePC initial.rip ⟨88, by decide⟩)) := ⟨rfl, cursor.live, cursor.image⟩
  refine ⟨_, path.append jump, finish, count.append ?_⟩
  simpa using pure_list_granted entry [⟨42, by decide⟩]


theorem refresh_copy1_prepare_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨88, by decide⟩ ready) :
    ∃ events, Replay initial.rip (continuation initial) ready events (refreshCopy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) ∧ AllGranted g initial events := by
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (refreshCopy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (refreshCopy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) at cc
  refine ⟨_, (a.append b).append c, cc, ?_⟩
  apply AllGranted.append
  · apply AllGranted.append
    · simpa using pure_list_granted entry [⟨88, by decide⟩]
    · simpa using pure_list_granted entry [⟨89, by decide⟩]
  · simpa using pure_list_granted entry [⟨90, by decide⟩]

theorem refresh_copy1_call_granted {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final))
    (facts : RefreshCopy1Ready initial ready final) :
    EventGranted g initial (observe (refreshCopy1Arg3 initial ready final) (instructionAt ⟨91, by decide⟩)) := by
  have slice := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have h := caller_write_granted entry ⟨91, by decide⟩ (region := stack initial)
    (address := initial.regs.rsp - 96#64) (width := 8) (by simp [writeRegions])
    (fun j fit => slice.2 _ (by
      simpa [stackSlice] using Discv5.Bucket.X86_64.offset_in slice.1 fit))
  have pc := cursor.pc
  have sp : (refreshCopy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _
    exact facts.stackPointer
  change EventGranted g initial ⟨(refreshCopy1Arg3 initial ready final).rip,5,none,
    some ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64,8)⟩
  rw [pc, sp, BitVec.sub_sub]
  exact h

theorem refresh_copy_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) (allowed : last.regs.rax ≠ 0#64) :
    ∃ finished trace, Replay initial.rip (continuation initial) last trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  have zeroFacts := refresh_zero_ready entry run equalDone done accepted fitsDone selected
  have facts0 := refresh_copy1_facts entry run equalDone done accepted fitsDone selected
  obtain ⟨_, before, cursor0, beforeGrant⟩ := refresh_enter_copy_granted entry run equalDone done accepted fitsDone allowed
  change Cursor initial ⟨88, by decide⟩ (refreshCopyReady initial last) at cursor0
  obtain ⟨_, setup1, callCursor, setupGrant⟩ := refresh_copy1_prepare_granted (final := final) entry cursor0
  have call := native_refresh_copy1_call entry callCursor
  obtain ⟨first, firstTrace, steps, firstDone, native, nativeLength, _, live1, _, _⟩ := refresh_copy1_completed entry zeroFacts facts0
  have firstRun := refresh_copy1_actual_granted entry zeroFacts facts0 firstDone
  have cursor1 := refresh_copy1_return_cursor entry zeroFacts facts0 firstDone live1
  have facts1 := refresh_copy2_ready entry zeroFacts facts0 firstDone live1
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  have record : (refreshCopyReady initial last).regs.rbp = recordBase initial := by
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.2.1
  have record1 := refresh_copy1_record entry zeroFacts facts0 firstDone record
  obtain ⟨second, secondTrace, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry zeroFacts facts1
  obtain ⟨_, run2', grant2⟩ := copy2_return_granted entry zeroFacts facts1 cursor1 done2
  have next2 := copy2_return_cursor entry zeroFacts facts1 done2 live2
  have facts2 := copy3_ready entry zeroFacts facts1 done2 live2
  have record2 := copy2_record entry zeroFacts facts1 done2 record1
  obtain ⟨third, thirdTrace, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry zeroFacts facts2
  obtain ⟨_, run3', grant3⟩ := copy3_return_granted entry zeroFacts facts2 next2 done3
  have next3 := copy3_return_cursor entry zeroFacts facts2 done3 live3
  have facts3 := copy4_ready entry zeroFacts facts2 done3 live3
  have record3 := copy3_record entry zeroFacts facts2 done3 record2
  obtain ⟨_, fields, cursor4, fieldsGrant⟩ := install_fields_granted entry zeroFacts next3 facts3.slot facts3.source record3
  obtain ⟨_, setup4, cursor5, setup4Grant⟩ := copy4_prepare_granted entry cursor4
  have call4 := native_copy4_call entry cursor5
  obtain ⟨fourth, fourthTrace, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry zeroFacts facts3 record3
  have child4 := copy4_actual_granted entry zeroFacts facts3 record3 done4
  have next4 := copy4_return_cursor entry zeroFacts facts3 record3 done4 live4
  have saved := refresh_saved entry run zeroFacts facts0 facts1 facts2 facts3 record3 firstDone done2 done3 done4
    (fun p hp => refresh_ready_above entry run equalDone done accepted fitsDone hp)
  have sp := (copy4_registers entry zeroFacts facts3 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ (copy4_entry entry zeroFacts facts3 record3) done4
  have fourthStack : fourth.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨_, finished, exit, rip, exitGrant⟩ := install_finish_granted entry next4 fourthStack saved.1 saved.2
  have callGrant : AllGranted g initial [observe (refreshCopy1Arg3 initial (refreshCopyReady initial last) final) (instructionAt ⟨91, by decide⟩)] := by
    intro item member; simp only [List.mem_singleton] at member; subst item
    exact refresh_copy1_call_granted entry callCursor facts0
  have call4Grant : AllGranted g initial [observe (copy4Arg initial (refreshCopyReady initial last) third) (instructionAt ⟨107, by decide⟩)] := by
    intro item member; simp only [List.mem_singleton] at member; subst item
    exact copy4_call_granted entry cursor5 facts3.stackPointer
  refine ⟨finished, _, (((((((((before.append setup1).append call).append firstRun.1).append run2').append run3').append fields).append setup4).append call4).append child4.1).append exit, rip, ?_⟩
  exact (((((((((beforeGrant.append setupGrant).append callGrant).append firstRun.2).append grant2).append grant3).append fieldsGrant).append setup4Grant).append call4Grant).append child4.2).append exitGrant


theorem refresh_denied_granted {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished trace, Replay initial.rip (continuation initial) last trace finished ∧
      finished.rip = continuation initial ∧ AllGranted g initial trace := by
  have branch := refresh_result_decision_granted entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [denied, if_pos] at branch
  obtain ⟨_, path, cursor, grants⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact refresh_ready_above entry run equalDone done accepted fitsDone hp
  have saved := saved_from_above entry run prior
  have frame := refresh_return_frame entry run equalDone done accepted fitsDone
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := frame.2.2.1
  obtain ⟨_, finished, tail, rip, tailGrant⟩ := retain_finish_granted entry cursor sp saved.1 saved.2
  exact ⟨finished, _, path.append tail, rip, grants.append tailGrant⟩


theorem known_tail_granted {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (selected : findIndex initial enr = some i) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.rip = continuation initial ∧ AllFrameGranted g initial trace := by
  have result := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have present : found.regs.rax ≠ 0#64 := result ▸ find_slot_nonzero entry fit
  by_cases old : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
  · obtain ⟨finished, _, path, rip, grant⟩ := known_retained_granted entry run equalDone done present selected old
    exact ⟨finished, _, path, rip, grant.byteGranted⟩
  · obtain ⟨_, path, _, grant⟩ := refresh_prepare_granted entry run equalDone done present selected old
    have call := native_refresh_fits_call entry run equalDone done present old
    obtain ⟨last, childTrace, nativeTrace, complete, native, _, nativeBound, _, _, _, _, _⟩ :=
      native_refresh_fits_completed entry run equalDone done accepted
    have child := refresh_fits_completed_granted entry run equalDone done accepted complete
    have callGrant : AllFrameGranted g initial [observe (refreshArg4 initial found) (instructionAt ⟨37, by decide⟩)] := by
      intro item member; simp only [List.mem_singleton] at member; subst item
      exact (refresh_fits_call_granted entry run equalDone done present selected old).byteGranted
    by_cases denied : last.regs.rax = 0#64
    · obtain ⟨finished, _, tail, rip, tailGrant⟩ := refresh_denied_granted entry run equalDone done accepted complete denied
      exact ⟨finished, _, ((path.append call).append child.1).append tail, rip,
        ((grant.byteGranted.append callGrant).append child.2).append tailGrant.byteGranted⟩
    · obtain ⟨finished, _, tail, rip, tailGrant⟩ := refresh_copy_granted entry run equalDone done accepted complete selected denied
      exact ⟨finished, _, ((path.append call).append child.1).append tail, rip,
        ((grant.byteGranted.append callGrant).append child.2).append tailGrant.byteGranted⟩

theorem native_all_granted {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ AllFrameGranted g initial trace := by
  by_cases rejected : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 = 0#64
  · obtain ⟨finished, trace, run, rip, _, grants⟩ := rejected_native_granted entry rejected
    exact ⟨finished, trace, run, rip, grants.byteGranted⟩
  · by_cases self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64
    · obtain ⟨finished, trace, run, rip, grants⟩ := self_native_granted entry rejected self
      exact ⟨finished, trace, run, rip, grants.byteGranted⟩
    · have different : Discv5.Reference.byteEqual
          (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
          (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64 := Classical.not_not.mp self
      cases selection : findIndex initial enr with
      | none => exact absent_native_granted entry rejected different selection
      | some i =>
        obtain ⟨child, final, found, sites, childEvents, before, run, equalDone, done, path, grant⟩ :=
          find_return_native_granted entry rejected different
        obtain ⟨finished, _, tail, rip, tailGrant⟩ := known_tail_granted entry run equalDone done rejected selection
        exact ⟨finished, _, path.append tail, rip, grant.append tailGrant⟩

theorem native_prefix_frame_granted {g : Grants} {initial middle : Cpu} {trace : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace middle) :
    AllFrameGranted g initial trace := by
  obtain ⟨finished, fullTrace, full, returned, granted⟩ := native_all_granted entry
  obtain ⟨suffix, eq, _⟩ := path.completion_suffix full returned
  intro event member
  apply granted event
  rw [eq]
  exact List.mem_append_left suffix member

theorem native_prefix_granted {g : Grants} {initial middle : Cpu} {trace : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace middle) :
    AllByteGranted g initial trace := fun event member =>
  (native_prefix_frame_granted entry path event member).byteGranted

theorem native_reference_prefix_granted {g : Grants} {initial middle : Cpu} {events : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial events middle) :
    AllByteGranted g initial events ∧
    ∃ finished suffix, Replay initial.rip (continuation initial) middle suffix finished ∧
      AllByteGranted g initial suffix ∧ finished.rip = continuation initial ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      events.length + suffix.length ≤ 256970 := by
  obtain ⟨finished, all, full, rip, rsp, value, kept, frame, bound, _⟩ := native_reference_pointer entry
  have grants := native_prefix_granted entry full
  obtain ⟨suffix, eq, rest⟩ := path.completion_suffix full rip
  have suffixGrant : AllByteGranted g initial suffix := by
    intro event member
    apply grants event
    rw [eq]
    exact List.mem_append_right events member
  have prefixGrant := native_prefix_granted entry path
  refine ⟨prefixGrant, finished, suffix, rest, suffixGrant, rip, rsp, value, kept, frame, ?_⟩
  rw [eq, List.length_append] at bound
  exact bound

end Discv5.NodeAdd.X86_64
