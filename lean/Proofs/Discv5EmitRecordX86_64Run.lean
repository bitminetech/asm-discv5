import Proofs.Discv5EmitRecordX86_64Record

namespace Discv5.EmitRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spillRegister spills writeN_outside read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes)

set_option maxRecDepth 6500
set_option maxHeartbeats 9000000

def Saved (s : Cpu) (m : Mem) : Prop :=
  ∀ i < 6, m.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i)

theorem action_saved {g : Grants} {actual : Nat} {s : Cpu} {m : Mem}
    (entry : Entry g actual s) (boundary : Boundary s m) : Saved s m := by
  intro i fit
  have eq : m.readSize .q (spillAddress s (i + 1)) = (spills s 6).readSize .q (spillAddress s (i + 1)) := by
    apply read_word_unchanged
    intro j hi
    have owned := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hi
    rw [boundary _ (stack_apart entry _ owned)
      (fun box => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 _ box owned), action_spill]
    exact writeN_outside _ _ _ _ 8 (separate_spills entry (by omega) (by decide : 8 ≤ 8) (by omega) j hi)
  exact eq.trans (saved_spill entry 6 (by decide) fit)

theorem copy_saved {g : Grants} {actual : Nat} {s v : Cpu} {m : Mem} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.rax = (actionBytes s).base)
    (lengthReg : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (saved : Saved s v.mem)
    (preserved : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyEntryState s v)).Contains a →
      m.read a = (copyEntryState s v).mem.read a) :
    Saved s m := by
  intro i hi
  have same : m.readSize .q (spillAddress s (i+1)) = v.mem.readSize .q (spillAddress s (i+1)) := by
    apply read_word_unchanged
    intro j hj
    let a := spillAddress s (i+1) + BitVec.ofNat 64 j
    have owned : (stack s).Contains a := spill_span entry (by omega : 0 < i+1) (by omega : i+1 ≤ 8) j hj
    have outLoan : ¬(Discv5.Action.X86_64.loan s).Contains a :=
      fun h => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a h owned
    rw [preserved a (fun h => outLoan (action_in_loan entry fits a (copy_destination_subset entry fits out lengthReg a h)))]
    change (((lengthStore s v).mem).writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
    rw [stored_memory out]
    unfold Mem.writeSize
    rw [writeN_outside, writeN_outside]
    · intro k hk eq
      have contained := group_span (action_valid entry fits) (off := 16) (n := 8) (by change 16 + 8 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) k hk
      exact outLoan (eq ▸ action_in_loan entry fits _ contained)
    · exact separate_spills entry (by omega : i+1 ≤ 8) (by decide : 8 ≤ 8) (by omega) j hj
  exact same.trans (saved i hi)

theorem outer_frame {g : Grants} {actual : Nat} {s : Cpu} {m : Mem} (entry : Entry g actual s)
    (boundary : Boundary s m) : AuthorityFrame s m :=
  boundary.bodyFrame entry

theorem copy_outer_frame {g : Grants} {actual : Nat} {s v : Cpu} {m : Mem}
    (entry : Entry g actual s) (fits : Fits s) (out : v.regs.rax = (actionBytes s).base)
    (lengthReg : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (before : AuthorityFrame s (copyEntryState s v).mem)
    (after : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyEntryState s v)).Contains a → m.read a = (copyEntryState s v).mem.read a) :
    AuthorityFrame s m :=
  fun a offStack offNested offLoan =>
    (after a (fun x => offLoan (action_in_loan entry fits a (copy_destination_subset entry fits out lengthReg a x)))).trans
      (before a offStack offNested offLoan)

theorem return_saved (s u : Cpu) :
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → (returned s u).regs.get r = s.regs.get r := by
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem action_return_stack (s : Cpu) :
    (actionEntryState s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = _
  rw [← Discv5.Bucket.X86_64.spill_one_less s 7, BitVec.sub_add_cancel]

theorem copy_return_stack (s v : Cpu) :
    (copyEntryState s v).regs.rsp + 8#64 = spillAddress s 7 :=
  action_return_stack s

theorem returned_memory (s u : Cpu) : (returned s u).mem = u.mem := by
  dsimp only [returned, popState, gapRemoved, arithmeticAt, registerAt]

def ReturnedEffects (s u : Cpu) : Prop :=
  u.flags.df = s.flags.df ∧ u.fsBase = s.fsBase ∧ u.gsBase = s.gsBase ∧ u.oracle.bits = s.oracle.bits

theorem returned_effects {s u : Cpu} (effects : ReturnedEffects s u) :
    ReturnedEffects s (returned s u) := by
  dsimp only [ReturnedEffects, returned, popState, gapRemoved, arithmeticAt, registerAt]
  exact effects

theorem rejected_effects {s v : Cpu} (effects : ReturnedEffects s v) :
    ReturnedEffects s (rejectState s v) := by
  dsimp only [ReturnedEffects, rejectState, tested, Cpu.setRip]
  exact effects

structure CanonicalFacts (s t : Cpu) (trace : Transcript) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 701
  result : ∀ enr, Cache s enr → Result s t enr
  live : t.ms = none
  returned : t.rip = continuation s
  stack : t.regs.rsp = s.regs.rsp + 8#64
  registers : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  effects : ReturnedEffects s t
  outside : ∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.read a = s.mem.read a

theorem run {g : Grants} {actual : Nat} {s : Cpu} (action : CheckedAction) (copy : CheckedCopy)
    (entry : Entry g actual s) : ∃ t trace, CanonicalFacts s t trace := by
  have bound : cachedLength s ≤ 300 := entry.lengthLimit
  have rounded : length (cachedLength s) ≤ 328 := by unfold length dataOffset; omega
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, acted, actionRun, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨actionEnd, live, sp, regs⟩ := action.abi g actual u v acted valid actionRun
  have effect := action.effects g actual u v acted valid actionRun
  have result := action.reference g actual u v acted valid actionRun
  obtain ⟨boundary, branches⟩ := checked_result entry result
  have sp' := sp.trans (action_return_stack s)
  have at14 := actionEnd.trans (action_continuation s)
  have df : v.flags.df = false := effect.1.trans entry.forward
  have ready := outer_frame entry boundary
  have entered := prepare entry
  by_cases fits : Fits s
  · rw [if_pos fits] at branches
    obtain ⟨out, count, header, memory⟩ := branches
    have nz : v.regs.rax ≠ 0#64 := out.symm ▸ nonzero_output entry fits
    have src : v.regs.rbx = stateAddress s := regs .rbx (by simp)
    have lengthReg : v.regs.rbp = s.mem.readSize .q (lengthField s) := regs .rbp (by simp)
    have wrote := payload_frame entry fits ready out
    have passed := payload entry ready wrote live at14 sp' nz
    have m := copy_frame entry wrote
    let c := copyEntryState s v
    have validCopy := copy_entry entry fits out src lengthReg live df m
    obtain ⟨w, bytes, copied, wLive, bytesLen⟩ := (copy.termination (copyGrants g) c validCopy).1
    have copiedData := (copy.reference (copyGrants g) c w bytes validCopy copied).1
    have frame := (copy.memorySafety (copyGrants g) c w bytes validCopy copied).2
    obtain ⟨kept, spCopy, copiedEnd⟩ := copy.abi (copyGrants g) c w bytes validCopy copied
    have outReady : ReturnReady s w :=
      ⟨copiedEnd.trans (copy_continuation s v), wLive, spCopy.trans (copy_return_stack s v),
        copy_outer_frame entry fits out lengthReg m frame, copy_saved entry fits out lengthReg (action_saved entry boundary) frame⟩
    let t := returned s w
    let trace : Transcript := ⟨enterTrace s, acted, payloadTrace s v, bytes, returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.emitted (a := u) (b := v) (c := c) (d := w) (t := t)
        (before := enterTrace s) (payload := payloadTrace s v) (after := returnTrace s)
        (action := acted) (copied := bytes) entered rfl (action_continuation s)
        actionRun nz passed rfl (copy_continuation s v) copied (return_path entry outReady) rfl
    have terminalLive : t.ms = none := by
      change (popState s w 6).ms = none
      rw [pop_state_live]
      exact wLive
    have outside : ∀ a, ¬ LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        w.mem.read a = s.mem.read a := by
      intro a localOut outputOut countOut
      have sourceOut := frame a (fun h => outputOut (copy_destination_subset entry fits out lengthReg a h))
      rw [sourceOut]
      change (((lengthStore s v).mem).writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
      rw [stored_memory out]
      unfold Mem.writeSize
      rw [writeN_outside, writeN_outside, memory a (fun h => localOut (.inr h)) outputOut countOut]
      · exact action_frame entry a (fun h => localOut (.inl h))
      · intro i hi eq
        exact outputOut (eq ▸ group_span (action_valid entry fits) (off := 16) (n := 8) (by change 24 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) i hi)
      · intro i hi eq
        exact localOut (.inl (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi))
    have outsideFinal : ∀ a, ¬ LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        t.mem.read a = s.mem.read a := by
      rw [returned_memory s w]
      exact outside
    refine ⟨t, trace, ⟨completed, ?_, ?_, terminalLive, rfl, rfl, return_saved s w, ?_, outsideFinal⟩⟩
    · change 29 + acted.length + bytes.length ≤ 701
      change acted.length ≤ 40 + Discv5.Action.X86_64.size (actionEntryState s) at actionLength
      rw [request_size entry] at actionLength
      change bytes.length = v.regs.rbp.toNat + 4 at bytesLen
      rw [lengthReg] at bytesLen
      change bytes.length = cachedLength s + 4 at bytesLen
      omega
    · intro enr cached
      obtain ⟨encoded, exactEncoding, size, cache⟩ := cached.encoded
      unfold Result
      rw [reference_encoded _ _ exactEncoding, size, Action.reference_fits fits]
      dsimp only [Option.map]
      refine ⟨?_, outsideFinal⟩
      have exactCopy : readBytes w.mem c.regs.rdi (cachedLength s) =
          readBytes c.mem c.regs.rsi (cachedLength s) := by
        have cSize : c.regs.rdx.toNat = cachedLength s := congrArg BitVec.toNat lengthReg
        simpa only [cSize] using copiedData
      have written := record entry fits out lengthReg src size cache count header m exactCopy frame
      unfold Published at written ⊢
      rwa [returned_memory s w]
    · have copyDF := congrArg (fun x : Cpu => x.flags.df) kept
      have copyFS := congrArg Cpu.fsBase kept
      have copyGS := congrArg Cpu.gsBase kept
      have copyOracle := congrArg (fun x : Cpu => x.oracle.bits) kept
      change w.flags.df = v.flags.df at copyDF
      change w.fsBase = v.fsBase at copyFS
      change w.gsBase = v.gsBase at copyGS
      change w.oracle.bits = v.oracle.bits at copyOracle
      exact returned_effects ⟨copyDF.trans effect.1, copyFS.trans effect.2.1,
        copyGS.trans effect.2.2.1, copyOracle.trans effect.2.2.2⟩
  · rw [if_neg fits] at branches
    have reject := reject_branch entry ready live at14 branches.1
    have outReady : ReturnReady s (rejectState s v) := ⟨rfl, live, sp', ready, action_saved entry boundary⟩
    let t := returned s (rejectState s v)
    let trace : Transcript := ⟨enterTrace s, acted, [plain s 14, plain s 15], [], returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.dropped (a := u) (b := v) (c := rejectState s v) (t := t)
        (before := enterTrace s) (branch := [plain s 14, plain s 15]) (after := returnTrace s)
        (action := acted) entered rfl (action_continuation s) actionRun branches.1 reject rfl rfl
        (return_path entry outReady) rfl
    have terminalLive : t.ms = none := by
      change (popState s (rejectState s v) 6).ms = none
      rw [pop_state_live]
      exact live
    have terminalEffects : ReturnedEffects s t := returned_effects (rejected_effects effect)
    have intact (a : Address) (outside : ¬LocalWrite s a) : t.mem.read a = s.mem.read a := by
      rw [returned_memory s (rejectState s v)]
      dsimp only [rejectState, tested, Cpu.setRip]
      exact (branches.2 a (fun x => outside (.inr x))).trans (action_frame entry a (fun x => outside (.inl x)))
    refine ⟨t, trace, ⟨completed, ?_, ?_, terminalLive, rfl, rfl, return_saved s (rejectState s v),
      terminalEffects, fun a outside _ _ => intact a outside⟩⟩
    · change 24 + acted.length + 0 ≤ 701
      change acted.length ≤ 40 + Discv5.Action.X86_64.size (actionEntryState s) at actionLength
      rw [request_size entry] at actionLength
      omega
    · intro enr cached
      obtain ⟨encoded, exactEncoding, size, _⟩ := cached.encoded
      unfold Result
      rw [reference_encoded _ _ exactEncoding, size, Action.reference_short (Nat.lt_of_not_ge fits)]
      exact intact

end Discv5.EmitRecord.X86_64
