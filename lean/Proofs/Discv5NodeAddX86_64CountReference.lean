import Proofs.Discv5NodeAddX86_64CountLift
import Proofs.Discv5NodeAddReference

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd Discv5.Reference.NodeCount
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem count_table_byte {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {i j : Nat} (slotFit : i < 442) (byteFit : j < 448) :
    (countCallState initial last).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
      initial.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) := by
  apply count_mem_outside entry run equalDone done bucketDone accepted fitsDone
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

theorem count_table_word {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {i off : Nat} (slotFit : i < 442) (bound : off+8 ≤ 448) :
    (countCallState initial last).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact count_table_byte entry run equalDone done bucketDone accepted fitsDone slotFit (by omega)


theorem count_slot {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {i : Nat} (fit : i < 442) :
    Discv5.Model.NodeCount.X86_64.slotAt (countCallState initial last).mem
      (Discv5.Model.NodeCount.X86_64.tableBase (countCallState initial last)) i =
      ((view initial).slots i).countView := by
  have base : Discv5.Model.NodeCount.X86_64.tableBase (countCallState initial last) = tableBase initial := by
    have h := (count_regions entry run equalDone done bucketDone accepted fitsDone).2.2.1
    exact congrArg Region.base h
  rw [base]
  change (⟨(countCallState initial last).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 104),
    (countCallState initial last).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 105),
    (countCallState initial last).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 120)⟩ :
      Discv5.Reference.NodeCount.Slot) = _
  rw [count_table_byte entry run equalDone done bucketDone accepted fitsDone fit (j:=104) (by decide),
    count_table_byte entry run equalDone done bucketDone accepted fitsDone fit (j:=105) (by decide),
    count_table_word entry run equalDone done bucketDone accepted fitsDone fit (off:=120) (by decide)]
  rfl

theorem scan_agrees (left right : Nat → Discv5.Reference.NodeCount.Slot) (bucket kind : Address) (n : Nat)
    (equal : ∀ i<n, left i = right i) : scanSlots left bucket kind n = scanSlots right bucket kind n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ,prefix_succ,ih (fun i hi => equal i (by omega))]
    let acc := scanSlots right bucket kind n
    have oldest := prefix_oldest right bucket kind n
    change OldestSpec right bucket kind n acc.oldest at oldest
    change update left bucket kind acc n = update right bucket kind acc n
    unfold update
    dsimp only
    rw [equal n (by omega)]
    split
    · rfl
    · split
      · cases h : acc.oldest with
        | none => rfl
        | some i =>
          have valid : i<n := by rw [h] at oldest; exact oldest.1
          simp only [equal i (by omega)]
      · rfl

def countView (s : Cpu) (bucket kind : Address) : Discv5.Reference.NodeCount.Result :=
  Discv5.Reference.NodeCount.count (fun i => ((view s).slots i).countView) bucket kind

def expectedCount (s : Cpu) (bucket kind : Address) : Discv5.Requirements.NodeCount.X86_64.ABIResult :=
  let r := countView s bucket kind
  (BitVec.ofNat 64 r.count, Discv5.Reference.NodeCount.resultAddress (tableBase s) r.free,
    Discv5.Reference.NodeCount.resultAddress (tableBase s) r.oldest)

theorem count_result {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
 :
    Discv5.Requirements.NodeCount.X86_64.referenceResult (countCallState initial last) =
      expectedCount initial result.regs.rax 1 := by
  have same := scan_agrees
    (Discv5.Model.NodeCount.X86_64.slotAt (countCallState initial last).mem
      (Discv5.Model.NodeCount.X86_64.tableBase (countCallState initial last)))
    (fun i => ((view initial).slots i).countView) result.regs.rax 1 442
      (fun i fit => count_slot entry run equalDone done bucketDone accepted fitsDone fit)
  change Discv5.Reference.NodeCount.count _ _ _ = countView _ _ _ at same
  have base : Discv5.Model.NodeCount.X86_64.tableBase (countCallState initial last) = tableBase initial := by
    exact congrArg Region.base (count_regions entry run equalDone done bucketDone accepted fitsDone).2.2.1
  have regs := count_call_registers entry run equalDone done bucketDone accepted fitsDone
  unfold Discv5.Requirements.NodeCount.X86_64.referenceResult
    Discv5.Requirements.NodeCount.X86_64.bucket Discv5.Requirements.NodeCount.X86_64.kind expectedCount
  rw [regs.2.1, regs.2.2.1]
  dsimp only
  rw [same, base]

theorem native_count_completed {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
 :
    ∃ (counted : Cpu) (events : List Access),
      Replay initial.rip (continuation initial) (countCallState initial last) events counted ∧
      events.length ≤ Discv5.Requirements.NodeCount.X86_64.bound ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1 ∧
      counted.rip = sitePC initial.rip ⟨58, by decide⟩ ∧ counted.ms = none ∧
      counted.regs.rsp = initial.regs.rsp - 88#64 ∧
      counted.mem = (countCallState initial last).mem := by
  obtain ⟨counted, trace, complete, bound, value, pc, live, sp, mem⟩ :=
    count_completed entry run equalDone done bucketDone accepted fitsDone
  have pcEntry := (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.2
  have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
      (countCallState initial last) trace counted := by
    rw [← pcEntry]
    exact complete.1
  obtain ⟨events, path, len⟩ := inline_count entry child
  exact ⟨counted, events, path, len ▸ bound,
    value.trans (count_result entry run equalDone done bucketDone accepted fitsDone), pc, live, sp, mem⟩

end Discv5.NodeAdd.X86_64
