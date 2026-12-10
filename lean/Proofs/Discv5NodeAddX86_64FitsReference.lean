import Proofs.Discv5NodeAddX86_64FitsLift

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem fits_candidate {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPFits.X86_64.candidate (fitsCallState initial result) =
      subnetEndpoint (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 := by
  let p := initial.regs.rsp - 88#64
  have word (off : Nat) (bound : off + 8 ≤ 32) :
      (fitsCallState initial result).mem.readSize .q (p + BitVec.ofNat 64 off) =
        child.mem.readSize .q (p + BitVec.ofNat 64 off) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply fits_mem_scratch entry run equalDone done bucketDone
    have pos := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1 (show off+i < 32 by omega)
    simpa [stackSlice, p, BitVec.add_assoc, ← BitVec.ofNat_add] using pos
  have endpoint := congrArg Prod.snd run.2.2.2.2
  rw [endpoint_fields entry] at endpoint
  change Discv5.ENREndpoint.X86_64.readEndpoint child.mem (Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) = _ at endpoint
  rw [show Discv5.ENREndpoint.X86_64.destination (endpointCallState initial) = p from (endpoint_call_registers initial).2.1] at endpoint
  have related := congrArg subnetEndpoint endpoint
  unfold Discv5.IPFits.X86_64.candidate Discv5.IPFits.X86_64.endpoint Discv5.IPFits.X86_64.candidateBase
  rw [(fits_call_registers entry run equalDone done bucketDone).2.1]
  change (⟨(fitsCallState initial result).mem.readSize .q (p+BitVec.ofNat 64 8),
    ⟨(fitsCallState initial result).mem.readSize .q (p+BitVec.ofNat 64 16),
      (fitsCallState initial result).mem.readSize .q (p+BitVec.ofNat 64 24)⟩⟩ : Discv5.IPFits.Endpoint) = _
  rw [word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  exact related

theorem fits_table_byte {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {i j : Nat} (slotFit : i < 442) (byteFit : j < 448) :
    (fitsCallState initial result).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
      initial.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) := by
  apply fits_mem_outside entry run equalDone done bucketDone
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

theorem fits_table_word {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {i off : Nat} (slotFit : i < 442) (bound : off+8 ≤ 448) :
    (fitsCallState initial result).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fits_table_byte entry run equalDone done bucketDone slotFit (by omega)

theorem fits_slot {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {i : Nat} (fit : i < 442) :
    Discv5.IPFits.X86_64.slot (fitsCallState initial result) i =
      ⟨slotAddress (view initial) i, ((view initial).slots i).marker != 0,
        ((view initial).slots i).bucket, subnetEndpoint ((view initial).slots i).endpoint⟩ := by
  have base : Discv5.IPFits.X86_64.slotBase (fitsCallState initial result) i = slotAddress (view initial) i := by
    unfold Discv5.IPFits.X86_64.slotBase Discv5.IPFits.X86_64.tableBase
    rw [fits_stateBase entry run equalDone done bucketDone]
    change tableBase initial + BitVec.ofNat 64 (i*448) = tableBase initial + BitVec.ofNat 64 (448*i)
    rw [Nat.mul_comm i 448]
  let a := slotAddress (view initial) i
  have left : Discv5.IPFits.X86_64.slot (fitsCallState initial result) i =
      ⟨a, (fitsCallState initial result).mem.read (a+BitVec.ofNat 64 104) != 0,
        (fitsCallState initial result).mem.read (a+BitVec.ofNat 64 105),
        ⟨(fitsCallState initial result).mem.readSize .q (a+BitVec.ofNat 64 80),
          ⟨(fitsCallState initial result).mem.readSize .q (a+BitVec.ofNat 64 88),
           (fitsCallState initial result).mem.readSize .q (a+BitVec.ofNat 64 96)⟩⟩⟩ := by
    unfold Discv5.IPFits.X86_64.slot
    rw [base]
    unfold Discv5.IPFits.X86_64.endpoint Discv5.IPLAN.X86_64.endpointAddress
    dsimp only
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have right :
      (⟨slotAddress (view initial) i, ((view initial).slots i).marker != 0,
        ((view initial).slots i).bucket, subnetEndpoint ((view initial).slots i).endpoint⟩ : Discv5.IPFits.Slot) =
      ⟨a, initial.mem.read (a+BitVec.ofNat 64 104) != 0, initial.mem.read (a+BitVec.ofNat 64 105),
        ⟨initial.mem.readSize .q (a+BitVec.ofNat 64 80),
          ⟨initial.mem.readSize .q (a+BitVec.ofNat 64 88), initial.mem.readSize .q (a+BitVec.ofNat 64 96)⟩⟩⟩ := by
    change (⟨a, initial.mem.read (a+104#64) != 0, initial.mem.read (a+105#64),
      ⟨initial.mem.readSize .q (a+72#64+8#64),
        ⟨initial.mem.readSize .q (a+72#64+16#64),initial.mem.readSize .q (a+72#64+24#64)⟩⟩⟩ : Discv5.IPFits.Slot) = _
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [left, right, fits_table_byte entry run equalDone done bucketDone fit (j:=104) (by decide),
    fits_table_byte entry run equalDone done bucketDone fit (j:=105) (by decide),
    fits_table_word entry run equalDone done bucketDone fit (off:=80) (by decide),
    fits_table_word entry run equalDone done bucketDone fit (off:=88) (by decide),
    fits_table_word entry run equalDone done bucketDone fit (off:=96) (by decide)]

theorem fits_slots {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    (List.ofFn (fun i : Fin Discv5.IPFits.X86_64.slots => Discv5.IPFits.X86_64.slot (fitsCallState initial result) i.val)) =
      ipSlots (view initial) := by
  apply List.ext_getElem
  · unfold ipSlots
    rw [List.length_ofFn, List.length_map, List.length_range]
    rfl
  · intro i left right
    rw [List.getElem_ofFn]
    have valid : i < 442 := by
      change i < (List.map _ (List.range Discv5.Reference.NodeCount.slots)).length at right
      rw [List.length_map, List.length_range] at right
      exact right
    unfold ipSlots
    simp only [List.getElem_map, List.getElem_range]
    exact fits_slot entry run equalDone done bucketDone valid

theorem fits_result {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    (Discv5.IPFits.X86_64.result (fitsCallState initial result) != 0#64) =
      fits (view initial) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
        result.regs.rax 0 := by
  unfold Discv5.IPFits.X86_64.result fits
  rw [fits_policy entry run equalDone done bucketDone, fits_candidate entry run equalDone done bucketDone,
    fits_slots entry run equalDone done bucketDone,
    (fits_call_registers entry run equalDone done bucketDone).2.2.1,
    (fits_call_registers entry run equalDone done bucketDone).2.2.2.1]
  rfl

end Discv5.NodeAdd.X86_64
