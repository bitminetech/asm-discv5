import Proofs.Discv5EmitFoundX86_64AfterId

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills spill_one_less writeN_outside read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 9000000

theorem id_saved {g : Grants} {actual : Nat} {s v w : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.rax = (actionBytes s).base) (saved : Saved s v.mem)
    (copied : Copied (idEntryState s v) w events) : Saved s w.mem := by
  intro i hi
  have same : w.mem.readSize .q (spillAddress s (i+1)) = v.mem.readSize .q (spillAddress s (i+1)) := by
    apply read_word_unchanged
    intro j hj
    let a := spillAddress s (i+1) + BitVec.ofNat 64 j
    have owned : (stack s).Contains a := spill_span entry (by omega : 0 < i+1) (by omega : i+1 ≤ 8) j hj
    have outLoan : ¬(Discv5.Action.X86_64.loan s).Contains a :=
      fun h => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a h owned
    rw [copied.outside a (fun h => outLoan (action_in_loan entry fits a (id_destination_subset entry fits out a h)))]
    change (((lengthStore s v).mem).writeSize .q (spillAddress s 8) (idResume s.rip)).read a = _
    rw [stored_memory out]
    unfold Mem.writeSize
    rw [writeN_outside, writeN_outside]
    · intro k hk eq
      have contained := group_span (action_valid entry fits) (off := 48) (n := 8) (by
        change 48 + 8 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) k hk
      exact outLoan (eq ▸ action_in_loan entry fits _ contained)
    · exact separate_spills entry (by omega : i+1 ≤ 8) (by decide : 8 ≤ 8) (by omega) j hj
  exact same.trans (saved i hi)

theorem record_saved {g : Grants} {actual : Nat} {s v w : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r12 = (actionBytes s).base)
    (len : v.regs.rbp = s.mem.readSize .q (lengthField s)) (saved : Saved s v.mem)
    (copied : Copied (recordEntryState s v) w events) : Saved s w.mem := by
  intro i hi
  have same : w.mem.readSize .q (spillAddress s (i+1)) = v.mem.readSize .q (spillAddress s (i+1)) := by
    apply read_word_unchanged
    intro j hj
    let a := spillAddress s (i+1) + BitVec.ofNat 64 j
    have owned : (stack s).Contains a := spill_span entry (by omega : 0 < i+1) (by omega : i+1 ≤ 8) j hj
    have outLoan : ¬(Discv5.Action.X86_64.loan s).Contains a :=
      fun h => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a h owned
    rw [copied.outside a (fun h => outLoan (action_in_loan entry fits a (record_destination_subset entry fits out len a h)))]
    change (v.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
    unfold Mem.writeSize
    exact writeN_outside _ _ _ _ 8 (separate_spills entry (by omega : i+1 ≤ 8) (by decide : 8 ≤ 8) (by omega) j hj)
  exact same.trans (saved i hi)

theorem after_record_frame {g : Grants} {actual : Nat} {s v w : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r12 = (actionBytes s).base)
    (len : v.regs.rbp = s.mem.readSize .q (lengthField s)) (frame : AuthorityFrame s v.mem)
    (copied : Copied (recordEntryState s v) w events) : AuthorityFrame s w.mem := by
  have prior := record_frame entry frame
  intro a stack nested loan
  apply (copied.outside a ?_).trans (prior a stack nested loan)
  intro inside
  exact loan (action_in_loan entry fits a (record_destination_subset entry fits out len a inside))

theorem run_emitted_execution {g : Grants} {actual : Nat} {s : Cpu}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s) (fits : Fits s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 1000 ∧ t.ms = none ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) ∧
      AuthorityFrame s t.mem := by
  have limit : cachedLength s ≤ 300 := entry.lengthLimit
  have rounded : length (cachedLength s) ≤ 360 := by
    have bounds := record_length_bounds (cachedLength s)
    omega
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, acted, actionRun, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨actionEnd, live, sp, regs⟩ := action.abi g actual u v acted valid actionRun
  have effect := action.effects g actual u v acted valid actionRun
  obtain ⟨boundary, branches⟩ := checked_result entry (action.reference g actual u v acted valid actionRun)
  rw [if_pos fits] at branches
  obtain ⟨out, count, header, memory⟩ := branches
  have nz : v.regs.rax ≠ 0#64 := out.symm ▸ nonzero_output entry fits
  have list : v.regs.rbx = byteList s := regs .rbx (by simp)
  have len : v.regs.rbp = s.mem.readSize .q (lengthField s) := regs .rbp (by simp)
  have scratch : v.regs.r15 = s.regs.rdi := regs .r15 (by simp)
  have sp' := sp.trans (action_return_stack s)
  have at14 := actionEnd.trans (action_continuation s)
  have df : v.flags.df = false := effect.1.trans entry.forward
  have ready := outer_frame entry boundary
  have wrote := id_payload_frame entry fits ready out
  have passed := prepare_identifier entry ready wrote live at14 sp' nz
  have idFrame := id_frame entry wrote
  let c := idEntryState s v
  have validId := id_entry entry fits out scratch live df idFrame
  obtain ⟨w, idEvents, idDone⟩ := invoke_copy copy validId
  have after := after_identifier entry fits out idFrame idDone
  have output : w.regs.r12 = (actionBytes s).base := after.output.trans out
  have base : w.regs.rbx = byteList s := after.byteList.trans list
  have lengthReg : w.regs.rbp = s.mem.readSize .q (lengthField s) := after.length.trans len
  have direction : w.flags.df = false := after.direction.trans df
  have prepared := prepare_record entry after.frame idDone.live after.pc after.rsp
  have recordFrame := record_frame entry after.frame
  let d := recordEntryState s w
  have validRecord := record_entry entry fits output base after.offset lengthReg idDone.live direction recordFrame
  obtain ⟨z, bytes, recordDone⟩ := invoke_copy copy validRecord
  have restored : Saved s z.mem := record_saved entry fits output lengthReg
    (id_saved entry fits out (action_saved entry boundary) idDone) recordDone
  have outer := after_record_frame entry fits output lengthReg after.frame recordDone
  have retSP : z.regs.rsp = spillAddress s 7 := by
    rw [recordDone.stack]
    change spillAddress s 8 + 8#64 = spillAddress s 7
    rw [← spill_one_less s 7, BitVec.sub_add_cancel]
  have retPC : z.rip = copyResume s.rip := recordDone.returned.trans (record_continuation s w)
  have outReady : ReturnReady s z := ⟨retPC, recordDone.live, retSP, outer, restored⟩
  let t := returned s z
  let trace : Transcript := ⟨enterTrace s, acted, identifierTrace s v, idEvents, recordSetupTrace s w, bytes, returnTrace s⟩
  have completed : Completed s t trace :=
    Completed.emitted (a := u) (b := v) (c := c) (d := w) (e := d) (f := z) (t := t)
      (before := enterTrace s) (identifier := identifierTrace s v) (recordSetup := recordSetupTrace s w)
      (after := returnTrace s) (action := acted) (idEvents := idEvents) (copyEvents := bytes)
      (prepare entry) rfl (action_continuation s) actionRun nz passed rfl (id_continuation s v) idDone.completed
      prepared rfl (record_continuation s w) recordDone.completed (return_path entry outReady) rfl
  have terminalLive : t.ms = none := by
    change (popState s z 6).ms = none
    rw [pop_state_live]
    exact recordDone.live
  have frame : AuthorityFrame s t.mem := by
    rw [returned_memory]
    exact outer
  refine ⟨t, trace, completed, ?_, terminalLive, rfl, rfl, return_saved s z, frame⟩
  have idLength : idEvents.length = 36 := idDone.length
  have dataLength : bytes.length = cachedLength s + 4 := by
    rw [recordDone.length]
    change w.regs.rbp.toNat + 4 = _
    rw [lengthReg]
    rfl
  change acted.length ≤ 40 + Discv5.Action.X86_64.size (actionEntryState s) at actionLength
  rw [request_size entry] at actionLength
  change 35 + acted.length + idEvents.length + bytes.length ≤ 1000
  omega

end Discv5.EmitFound.X86_64
