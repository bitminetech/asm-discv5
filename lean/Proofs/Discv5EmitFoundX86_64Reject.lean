import Proofs.Discv5EmitFoundX86_64Branch
import Proofs.Discv5EmitFoundX86_64Reserve

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spillRegister spills writeN_outside read_word_unchanged)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 9000000

theorem stack_apart {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (a : Address)
    (inside : (stack s).Contains a) : ¬(actionStack s).Contains a := by
  intro h
  have low := entry.stackLower
  have a64 : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 :=
    BitVec.toNat_sub_of_le (show 64 ≤ s.regs.rsp.toNat by omega)
  have a128 : (s.regs.rsp - 128#64).toNat = s.regs.rsp.toNat - 128 := BitVec.toNat_sub_of_le low
  change (s.regs.rsp - 64#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 64#64).toNat + 64 at inside
  change (s.regs.rsp - 128#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 128#64).toNat + 64 at h
  omega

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

theorem outer_frame {g : Grants} {actual : Nat} {s : Cpu} {m : Mem} (entry : Entry g actual s)
    (boundary : Boundary s m) : AuthorityFrame s m :=
  boundary.bodyFrame entry

theorem return_saved (s u : Cpu) :
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → (returned s u).regs.get r = s.regs.get r := by
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem action_return_stack (s : Cpu) :
    (actionEntryState s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = _
  rw [← Discv5.Bucket.X86_64.spill_one_less s 7, BitVec.sub_add_cancel]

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


theorem run_rejected {g : Grants} {actual : Nat} {s : Cpu} (action : CheckedAction)
    (entry : Entry g actual s) (fits : ¬ Fits s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 701 ∧
      (∀ enr, Cache s enr → Result s t enr) ∧ t.ms = none ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) ∧
      ReturnedEffects s t ∧ (∀ a, ¬LocalWrite s a → t.mem.read a = s.mem.read a) := by
  have rounded : length (cachedLength s) ≤ 360 := by
    have bounds := record_length_bounds (cachedLength s)
    have limit : cachedLength s ≤ 300 := entry.lengthLimit
    omega
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, acted, actionRun, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨actionEnd, live, sp, regs⟩ := action.abi g actual u v acted valid actionRun
  have effect := action.effects g actual u v acted valid actionRun
  have result := action.reference g actual u v acted valid actionRun
  obtain ⟨boundary, branches⟩ := checked_result entry result
  have sp' := sp.trans (action_return_stack s)
  have at14 := actionEnd.trans (action_continuation s)
  have ready := outer_frame entry boundary
  have entered := prepare entry
  rw [if_neg fits] at branches
  have reject := reject_branch entry ready live at14 branches.1
  have outReady : ReturnReady s (rejectState s v) := ⟨rfl, live, sp', ready, action_saved entry boundary⟩
  let t := returned s (rejectState s v)
  let trace : Transcript := ⟨enterTrace s, acted, [plain s 14, plain s 15], [], [], [], returnTrace s⟩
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
  refine ⟨t, trace, completed, ?_, ?_, terminalLive, rfl, rfl, return_saved s (rejectState s v), terminalEffects, intact⟩
  · change 24 + acted.length + 0 + 0 ≤ 701
    change acted.length ≤ 40 + Discv5.Action.X86_64.size (actionEntryState s) at actionLength
    rw [request_size entry] at actionLength
    omega
  · intro enr cached
    obtain ⟨encoded, exactEncoding, size, _⟩ := cached.encoded
    unfold Result
    rw [reference_encoded _ _ _ exactEncoding, size, Action.reference_short (Nat.lt_of_not_ge fits)]
    exact intact

end Discv5.EmitFound.X86_64
