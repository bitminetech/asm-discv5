import Proofs.Discv5NodeAddX86_64RefreshEntry

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem refresh_candidate {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPFits.X86_64.candidate (refreshFitsCall initial found) =
      subnetEndpoint (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 := by
  let p := initial.regs.rsp - 88#64
  have word (off : Nat) (bound : off + 8 ≤ 32) :
      (refreshFitsCall initial found).mem.readSize .q (p + BitVec.ofNat 64 off) =
        child.mem.readSize .q (p + BitVec.ofNat 64 off) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply refresh_fits_scratch entry run equalDone done
    have pos := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1 (show off+i < 32 by omega)
    simpa [stackSlice, p, BitVec.add_assoc, ← BitVec.ofNat_add] using pos
  have endpoint := congrArg Prod.snd run.2.2.2.2
  rw [endpoint_fields entry] at endpoint
  change Discv5.ENREndpoint.X86_64.readEndpoint child.mem (Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) = _ at endpoint
  rw [show Discv5.ENREndpoint.X86_64.destination (endpointCallState initial) = p from (endpoint_call_registers initial).2.1] at endpoint
  have related := congrArg subnetEndpoint endpoint
  unfold Discv5.IPFits.X86_64.candidate Discv5.IPFits.X86_64.endpoint Discv5.IPFits.X86_64.candidateBase
  rw [(refresh_fits_registers entry run equalDone done).2.1]
  change (⟨(refreshFitsCall initial found).mem.readSize .q (p+BitVec.ofNat 64 8),
    ⟨(refreshFitsCall initial found).mem.readSize .q (p+BitVec.ofNat 64 16),
      (refreshFitsCall initial found).mem.readSize .q (p+BitVec.ofNat 64 24)⟩⟩ : Discv5.IPFits.Endpoint) = _
  rw [word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  exact related

theorem refresh_table_byte {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {i j : Nat} (slotFit : i < 442) (byteFit : j < 448) :
    (refreshFitsCall initial found).mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
      initial.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) := by
  apply refresh_fits_mem_outside entry run equalDone done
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

theorem refresh_table_word {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {i off : Nat} (slotFit : i < 442) (bound : off+8 ≤ 448) :
    (refreshFitsCall initial found).mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (slotAddress (view initial) i + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact refresh_table_byte entry run equalDone done slotFit (by omega)

theorem refresh_slot {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {i : Nat} (fit : i < 442) :
    Discv5.IPFits.X86_64.slot (refreshFitsCall initial found) i =
      ⟨slotAddress (view initial) i, ((view initial).slots i).marker != 0,
        ((view initial).slots i).bucket, subnetEndpoint ((view initial).slots i).endpoint⟩ := by
  have base : Discv5.IPFits.X86_64.slotBase (refreshFitsCall initial found) i = slotAddress (view initial) i := by
    unfold Discv5.IPFits.X86_64.slotBase Discv5.IPFits.X86_64.tableBase
    rw [refresh_fits_state entry run equalDone done]
    change tableBase initial + BitVec.ofNat 64 (i*448) = tableBase initial + BitVec.ofNat 64 (448*i)
    rw [Nat.mul_comm i 448]
  let a := slotAddress (view initial) i
  have left : Discv5.IPFits.X86_64.slot (refreshFitsCall initial found) i =
      ⟨a, (refreshFitsCall initial found).mem.read (a+BitVec.ofNat 64 104) != 0,
        (refreshFitsCall initial found).mem.read (a+BitVec.ofNat 64 105),
        ⟨(refreshFitsCall initial found).mem.readSize .q (a+BitVec.ofNat 64 80),
          ⟨(refreshFitsCall initial found).mem.readSize .q (a+BitVec.ofNat 64 88),
           (refreshFitsCall initial found).mem.readSize .q (a+BitVec.ofNat 64 96)⟩⟩⟩ := by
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
  rw [left, right, refresh_table_byte entry run equalDone done fit (j:=104) (by decide),
    refresh_table_byte entry run equalDone done fit (j:=105) (by decide),
    refresh_table_word entry run equalDone done fit (off:=80) (by decide),
    refresh_table_word entry run equalDone done fit (off:=88) (by decide),
    refresh_table_word entry run equalDone done fit (off:=96) (by decide)]

theorem refresh_slots {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (List.ofFn (fun i : Fin Discv5.IPFits.X86_64.slots => Discv5.IPFits.X86_64.slot (refreshFitsCall initial found) i.val)) =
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
    exact refresh_slot entry run equalDone done valid


theorem refresh_selected_bucket {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (selected : findIndex initial enr = some i) :
    found.regs.rax = slotAddress (view initial) i ∧
      (found.mem.read (found.regs.rax + 105#64)).zeroExtend 64 = ((view initial).slots i).bucket.zeroExtend 64 := by
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have result := X86_64.discv5_node_find.equal.reference (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  rw [find_result_original entry run equalDone] at result
  change found.regs.rax = ((findIndex initial enr).map (slotAddress (view initial))).getD 0 at result
  rw [selected] at result
  simp only [Option.map, Option.getD] at result
  refine ⟨result, ?_⟩
  rw [result]
  apply congrArg (fun b : BitVec 8 => b.zeroExtend 64)
  change found.mem.read (slotAddress (view initial) i + 105#64) =
    initial.mem.read (slotAddress (view initial) i + 105#64)
  apply (find_result_frame entry run equalDone done).2.2
  intro hit
  have member : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have ne : tableLoan initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 442*448 = 192 at h; omega
  apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
  unfold slotAddress view Discv5.Reference.NodeCount.slotAddress
  have bound : 448*i+105 < 442*448 := by omega
  have position := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) bound
  simpa only [tableLoan, Discv5.Reference.NodeCount.slotSize, BitVec.ofNat_add, BitVec.add_assoc] using position

theorem refresh_reference_result {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) :
    (last.regs.rax != 0#64) = fits (view initial)
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
      (((view initial).slots i).bucket.zeroExtend 64) (slotAddress (view initial) i) := by
  have value := X86_64.discv5_ip_fits.equal.reference (fitsAuthority g) _ _ _
    (refresh_fits_entry entry run equalDone done accepted) fitsDone
  rw [value]
  have bucket := refresh_selected_bucket entry run equalDone done selected
  unfold Discv5.IPFits.X86_64.result fits
  rw [refresh_fits_policy entry run equalDone done, refresh_candidate entry run equalDone done,
    refresh_slots entry run equalDone done,
    (refresh_fits_registers entry run equalDone done).2.2.1,
    (refresh_fits_registers entry run equalDone done).2.2.2.1, bucket.2, bucket.1]
  rfl

def refreshCopyReady (initial last : Cpu) :=
  (refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)

theorem refresh_return_nonvolatile {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    last.regs.r12 = found.regs.rax ∧ last.regs.rbx = enrBase initial ∧
      last.regs.rbp = recordBase initial ∧ last.regs.r15 = scratchBase initial ∧ last.flags.df = false := by
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _
    (refresh_fits_entry entry run equalDone done accepted) fitsDone
  have nv := abi.2.2.2.1
  unfold Discv5.IPFits.X86_64.Nonvolatile at nv
  have regs := find_return_registers entry run equalDone done
  have df := congrArg (fun c : Cpu => c.flags.df) abi.2.2.2.2
  have initialDF := (refresh_fits_live entry run equalDone done).2
  simp [Discv5.IPFits.X86_64.ambient] at df
  simp [refreshFitsCall, refreshArg4, refreshArg3, refreshArg2, refreshArg1, refreshStart,
    knownCompared, knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, regs] at nv
  exact ⟨nv.2.2.1, nv.1, nv.2.1, nv.2.2.2.2.2, df.trans initialDF⟩

theorem refresh_zero_ready {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) : ZeroReady initial (refreshCopyReady initial last) := by
  have frame := refresh_return_frame entry run equalDone done accepted fitsDone
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  have slot := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact frame.2.1
  · exact frame.2.2.1
  · simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, Flags.logic, Flags.fromResult] using regs.2.2.2.2
  · exact frame.2.2.2
  · refine ⟨i, fit, ?_⟩
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1] using slot

end Discv5.NodeAdd.X86_64
