import Proofs.Discv5NodeAddX86_64CountSecond

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd Discv5.Reference.NodeCount
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false


theorem count_second_table_byte {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)
    {i j : Nat} (slotFit : i < 442) (byteFit : j < 448) :
    (countSecondCallState initial counted).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
      initial.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) := by
  apply count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem
  intro hit
  have member : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have ne : tableLoan initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 442*448 = 192 at h; omega
  apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
  unfold slotAddress view Discv5.Reference.NodeCount.slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show Discv5.Reference.NodeCount.slotSize * i + j < 442*448 by
    simp only [Discv5.Reference.NodeCount.slotSize]
    omega)

theorem count_second_table_word {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)
    {i off : Nat} (slotFit : i < 442) (bound : off+8 ≤ 448) :
    (countSecondCallState initial counted).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact count_second_table_byte entry run equalDone done bucketDone accepted fitsDone complete sp live mem slotFit (by omega)


theorem count_second_slot {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)
    {i : Nat} (fit : i < 442) :
    Discv5.Model.NodeCount.X86_64.slotAt (countSecondCallState initial counted).mem
      (Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState initial counted)) i =
      ((view initial).slots i).countView := by
  have base : Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState initial counted) = tableBase initial := by
    have h := (count_second_regions entry run equalDone done bucketDone accepted fitsDone complete sp mem).2.2.1
    exact congrArg Region.base h
  rw [base]
  change (⟨(countSecondCallState initial counted).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 104),
    (countSecondCallState initial counted).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 105),
    (countSecondCallState initial counted).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 120)⟩ :
      Discv5.Reference.NodeCount.Slot) = _
  rw [count_second_table_byte entry run equalDone done bucketDone accepted fitsDone complete sp live mem fit (j:=104) (by decide),
    count_second_table_byte entry run equalDone done bucketDone accepted fitsDone complete sp live mem fit (j:=105) (by decide),
    count_second_table_word entry run equalDone done bucketDone accepted fitsDone complete sp live mem fit (off:=120) (by decide)]
  rfl

theorem count_second_result {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)
 :
    Discv5.Requirements.NodeCount.X86_64.referenceResult (countSecondCallState initial counted) =
      expectedCount initial result.regs.rax 2 := by
  have same := scan_agrees
    (Discv5.Model.NodeCount.X86_64.slotAt (countSecondCallState initial counted).mem
      (Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState initial counted)))
    (fun i => ((view initial).slots i).countView) result.regs.rax 2 442
      (fun i fit => count_second_slot entry run equalDone done bucketDone accepted fitsDone complete sp live mem fit)
  change Discv5.Reference.NodeCount.count _ _ _ = countView _ _ _ at same
  have base : Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState initial counted) = tableBase initial := by
    exact congrArg Region.base (count_second_regions entry run equalDone done bucketDone accepted fitsDone complete sp mem).2.2.1
  have regs := count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp
  unfold Discv5.Requirements.NodeCount.X86_64.referenceResult
    Discv5.Requirements.NodeCount.X86_64.bucket Discv5.Requirements.NodeCount.X86_64.kind expectedCount
  rw [regs.2.1, regs.2.2.1]
  dsimp only
  rw [same, base]

theorem native_second_count_completed {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)
 :
    ∃ (resultState : Cpu) (events : List Access),
      Replay initial.rip (continuation initial) (countSecondCallState initial counted) events resultState ∧
      events.length ≤ Discv5.Requirements.NodeCount.X86_64.bound ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues resultState = expectedCount initial result.regs.rax 2 ∧
      resultState.rip = sitePC initial.rip ⟨67, by decide⟩ ∧ resultState.ms = none ∧
      resultState.regs.rsp = initial.regs.rsp - 88#64 ∧
      resultState.mem = (countSecondCallState initial counted).mem := by
  obtain ⟨resultState, trace, completeSecond, bound, value, pc, alive, stack, memory⟩ :=
    count_second_completed entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  have pcEntry := (count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.2.1
  have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
      (countSecondCallState initial counted) trace resultState := by
    rw [← pcEntry]
    exact completeSecond.1
  obtain ⟨events, path, len⟩ := inline_count entry child
  exact ⟨resultState, events, path, len ▸ bound,
    value.trans (count_second_result entry run equalDone done bucketDone accepted fitsDone complete sp live mem),
    pc, alive, stack, memory⟩

end Discv5.NodeAdd.X86_64
