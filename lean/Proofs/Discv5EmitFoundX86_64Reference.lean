import Proofs.Discv5EmitFoundX86_64Record

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 9000000

theorem run_emitted_reference {g : Grants} {actual : Nat} {s : Cpu}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s) (fits : Fits s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 1000 ∧ (∀ enr, Cache s enr → Result s t enr) ∧ t.ms = none ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) ∧
      AuthorityFrame s t.mem ∧ ReturnedEffects s t ∧
      (∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.read a = s.mem.read a) := by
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
  have firstEffects : ReturnedEffects s w := by
    rcases effect with ⟨df, fs, gs, oracle⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun q => q.flags.df) idDone.kept).trans df
    · exact (congrArg Cpu.fsBase idDone.kept).trans fs
    · exact (congrArg Cpu.gsBase idDone.kept).trans gs
    · exact (congrArg (fun q => q.oracle.bits) idDone.kept).trans oracle
  have secondEffects : ReturnedEffects s z := by
    rcases firstEffects with ⟨df, fs, gs, oracle⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun q => q.flags.df) recordDone.kept).trans df
    · exact (congrArg Cpu.fsBase recordDone.kept).trans fs
    · exact (congrArg Cpu.gsBase recordDone.kept).trans gs
    · exact (congrArg (fun q => q.oracle.bits) recordDone.kept).trans oracle
  have intact := emitted_intact entry fits out output lengthReg memory idDone recordDone
  have reference : ∀ enr, Cache s enr → Result s t enr := by
    intro enr cached
    obtain ⟨encoded, exactEncoding, size, cache⟩ := cached.encoded
    unfold Result
    rw [reference_encoded _ _ _ exactEncoding, size, Action.reference_fits fits]
    dsimp only [Option.map]
    refine ⟨?_, ?_⟩
    · have published := published_record entry fits out scratch len output base after.offset lengthReg size cache count header idFrame recordFrame idDone recordDone
      unfold Published at published ⊢
      rw [returned_memory]
      exact published
    · intro a notStack noOutput noCount
      rw [returned_memory]
      exact intact a notStack noOutput noCount
  have unchanged (a : Address) (st : ¬LocalWrite s a) (dst : ¬(actionBytes s).Contains a) (count : ¬(usedWord s).Contains a) :
      t.mem.read a = s.mem.read a := by
    rw [returned_memory]
    exact intact a st dst count
  refine ⟨t, trace, completed, ?_, reference, terminalLive, rfl, rfl, return_saved s z, frame, returned_effects secondEffects, unchanged⟩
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
