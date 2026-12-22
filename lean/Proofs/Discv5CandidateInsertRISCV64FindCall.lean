import Proofs.Discv5CandidateInsertRISCV64Reject
import Proofs.Discv5CandidateInsertRISCV64Find

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr patchWord patch_word_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem spill_preserves_input {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) (readable : Readable p s a)
    (outside : ¬(callerStack s).Contains a) :
    (spillMemory p s n).mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (patchWord (spillMemory p s n) (p.physical (spillSlot s n)) (snapshot s n)).mem[(p.physical a).toNat]? = _
    rw [patch_word_outside]
    · exact ih (by omega)
    · intro j fj
      obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
      rw [← entry.platform.contiguous _ (fun k fk => .inl (span k fk)) aligned j fj]
      intro alias
      have apart : spillSlot s n + BitVec.ofNat 64 j ≠ a := by
        intro hit
        exact outside (hit ▸ span j fj)
      exact entry.platform.backingSeparate _ _ apart (.inl (span j fj)) (.inl readable) alias.symm

theorem lookup_byte_before_find {p : Placement} {s t : Machine} {base a : Address}
    (entry : Entry p s base) (memory : t.mem = (spillMemory p s 13).mem)
    (inside : (lookupLoan s).Contains a) : (view p t).byteAt a = (view p s).byteAt a := by
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [memory, spill_preserves_input entry 13 (by decide) (.inr (.inr (.inr (.inl inside))))
    (fun overlapped => entry.stackSeparate a (.inl overlapped) inside)]

theorem lookup_count_before_find {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (memory : t.mem = (spillMemory p s 13).mem)
    (a0 : t.regs.get? .x10 = some (lookup s)) :
    Discv5.CandidateFind.RISCV64.count p t = count p s s := by
  unfold Discv5.CandidateFind.RISCV64.count Discv5.CandidateFind.RISCV64.countAddress
    Discv5.CandidateFind.RISCV64.lookup count countAddress
  rw [a0, Option.getD_some]
  apply congrArg BitVec.toNat
  apply mappedBytes_congr_at
  intro j fj
  exact lookup_byte_before_find entry memory (table_within_lookup entry (count_span entry j fj))

theorem find_call {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Cursor p s base 26 u ∧ SpillIntact p s u ∧
      u.regs.get? .x9 = some (lookup s) ∧ u.regs.get? .x18 = some (node s) ∧
      (∃ before, before.mem = (spillMemory p s 13).mem ∧
        before.regs.get? .x10 = some (lookup s) ∧ before.regs.get? .x11 = some (node s) ∧
        Discv5.CandidateFind.RISCV64.Returned p before u ∧
        (∀ a, (lookupLoan s).Contains a → (view p u).byteAt a = (view p s).byteAt a)) := by
  obtain ⟨prefixTrace, t, run, cursor, keepLookup, keepNode, ret, mem, savedRegs⟩ := compare_call entry checked
  rw [if_neg distinct] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 0 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  let a := jumpTo t (sitePC base 23)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (23 : SiteIndex)) entry .x10 0 false false 150 known rfl rfl rfl
  let b := writeAdvance base 23 a .x10 (lookup s) (sitePC base 24)
  obtain ⟨first, cb⟩ :=
    ca.moveAt (j := (24 : SiteIndex)) entry .x10 .x9 (lookup s)
      (by simpa [prepared, jumpTo, Gpr.read, read_put_other] using keepLookup) rfl rfl
  let c := writeAdvance base 24 b .x11 (node s) (sitePC base 25)
  obtain ⟨second, cc⟩ :=
    cb.moveAt (j := (25 : SiteIndex)) entry .x11 .x18 (node s)
      (by simpa [prepared, jumpTo, writeAdvance, Gpr.read, Gpr.write, read_put_other] using keepNode) rfl rfl
  let before := enterChild base 58 .find c
  obtain ⟨jump, f, pc, returnReg, _⟩ :=
    enter_child entry cc.frame 25 .find cc.pc (-234) rfl rfl rfl (child_halfword entry .find)
  have memBefore : before.mem = (spillMemory p s 13).mem := mem
  have callA0 : before.regs.get? .x10 = some (lookup s) := by
    simp [before, c, b, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have callA1 : before.regs.get? .x11 = some (node s) := by
    simp [before, c, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write, read_put_other] using cursor.stack
  have savedBefore (i : Nat) (fit : i < 13) : ∃ v, savedGpr before i = some v := by
    obtain ⟨v, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 58, returnReg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨v, by simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using val⟩
    | _ + 13 => omega
  have child := find_entry entry f pc callA0 callA1 sp returnReg
    (lookup_count_before_find entry memBefore callA0) savedBefore
  obtain ⟨out, trace, executed, _⟩ := child_terminates (base := base) checked .find p child
  obtain ⟨result, abi, outside, metadata⟩ := find_returns checked child executed
  have bound : link before = resumePC base 58 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 58) from returnReg]
    rfl
  have resume : out.regs.get? .PC = some (resumePC base 58) := abi.1.trans (congrArg some bound)
  have nonstop : childPC base .find ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .find, child_code_listed base .find, ?_⟩
    change (childPC base .find).toNat ≤ (childPC base .find).toNat ∧
      (childPC base .find).toNat < (childPC base .find).toNat + 112
    omega
  have step : Replay base (link s) before trace out := by
    have joined := Replay.child .find 58 (by decide +kernel) pc nonstop returnReg executed resume (.done out)
    simpa only [List.append_nil] using joined
  have childStackFits := childStack_base sp
  have restore : SpillIntact p s out := by
    intro addr own
    have low : (childStack s).base.toNat = (stackPointer s).toNat - 224 := by
      exact BitVec.toNat_sub_of_le (by have h := entry.stackBelow; exact h)
    have here := stack_nat entry
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := by
        intro hit
        have other : (childStack s).Contains addr := hit ▸ writeChild
        change (childStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (childStack s).base.toNat + 112 at other
        change (callerStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (callerStack s).base.toNat + 112 at own
        rw [low] at other
        rw [here] at own
        have noted := entry.stackBelow
        omega
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild)) (.inr (.inl own)) alias.symm
    exact (outside _ apart).trans (congrArg (fun memory => memory[(p.physical addr).toNat]?) memBefore)
  refine ⟨_, out, ((((run.append branchRun).append first).append second).append jump).append step,
    ⟨f.find entry abi.2.2.2 childStackFits outside metadata, resume, abi.2.1.trans sp⟩, restore, ?_, ?_,
    before, memBefore, callA0, callA1, result, ?_⟩
  · exact (abi.2.2.1 2 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepLookup)
  · exact (abi.2.2.1 3 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepNode)
  · intro addr inside
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := fun hit => entry.stackSeparate addr (.inr (hit ▸ writeChild)) inside
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild))
        (.inl (.inr (.inr (.inr (.inl inside))))) alias.symm
    change (out.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [outside _ apart]
    exact lookup_byte_before_find entry memBefore inside


theorem find_call_bound {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Cursor p s base 26 u ∧ SpillIntact p s u ∧
      u.regs.get? .x9 = some (lookup s) ∧ u.regs.get? .x18 = some (node s) ∧
      (∃ before, before.mem = (spillMemory p s 13).mem ∧
        before.regs.get? .x10 = some (lookup s) ∧ before.regs.get? .x11 = some (node s) ∧
        Discv5.CandidateFind.RISCV64.Returned p before u ∧
        (∀ a, (lookupLoan s).Contains a → (view p u).byteAt a = (view p s).byteAt a)) ∧ trace.length ≤ 5233 := by
  obtain ⟨prefixTrace, t, run, cursor, keepLookup, keepNode, ret, mem, savedRegs, prefixBound⟩ := compare_call_bound entry checked
  rw [if_neg distinct] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 0 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  let a := jumpTo t (sitePC base 23)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (23 : SiteIndex)) entry .x10 0 false false 150 known rfl rfl rfl
  let b := writeAdvance base 23 a .x10 (lookup s) (sitePC base 24)
  obtain ⟨first, cb⟩ :=
    ca.moveAt (j := (24 : SiteIndex)) entry .x10 .x9 (lookup s)
      (by simpa [prepared, jumpTo, Gpr.read, read_put_other] using keepLookup) rfl rfl
  let c := writeAdvance base 24 b .x11 (node s) (sitePC base 25)
  obtain ⟨second, cc⟩ :=
    cb.moveAt (j := (25 : SiteIndex)) entry .x11 .x18 (node s)
      (by simpa [prepared, jumpTo, writeAdvance, Gpr.read, Gpr.write, read_put_other] using keepNode) rfl rfl
  let before := enterChild base 58 .find c
  obtain ⟨jump, f, pc, returnReg, _⟩ :=
    enter_child entry cc.frame 25 .find cc.pc (-234) rfl rfl rfl (child_halfword entry .find)
  have memBefore : before.mem = (spillMemory p s 13).mem := mem
  have callA0 : before.regs.get? .x10 = some (lookup s) := by
    simp [before, c, b, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have callA1 : before.regs.get? .x11 = some (node s) := by
    simp [before, c, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write, read_put_other] using cursor.stack
  have savedBefore (i : Nat) (fit : i < 13) : ∃ v, savedGpr before i = some v := by
    obtain ⟨v, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 58, returnReg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨v, by simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using val⟩
    | _ + 13 => omega
  have child := find_entry entry f pc callA0 callA1 sp returnReg
    (lookup_count_before_find entry memBefore callA0) savedBefore
  obtain ⟨out, trace, executed, _⟩ := child_terminates (base := base) checked .find p child
  have childBound : trace.length ≤ 4915 := by
    cases executed with
    | find call =>
      have limit := (checked.find.termination p before (childPC base .find) child).2 out _ call.1
      simpa [Discv5.CandidateFind.RISCV64.bound, Discv5.Reference.CandidateFind.capacity] using limit
  obtain ⟨result, abi, outside, metadata⟩ := find_returns checked child executed
  have bound : link before = resumePC base 58 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 58) from returnReg]
    rfl
  have resume : out.regs.get? .PC = some (resumePC base 58) := abi.1.trans (congrArg some bound)
  have nonstop : childPC base .find ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .find, child_code_listed base .find, ?_⟩
    change (childPC base .find).toNat ≤ (childPC base .find).toNat ∧
      (childPC base .find).toNat < (childPC base .find).toNat + 112
    omega
  have step : Replay base (link s) before trace out := by
    have joined := Replay.child .find 58 (by decide +kernel) pc nonstop returnReg executed resume (.done out)
    simpa only [List.append_nil] using joined
  have childStackFits := childStack_base sp
  have restore : SpillIntact p s out := by
    intro addr own
    have low : (childStack s).base.toNat = (stackPointer s).toNat - 224 := by
      exact BitVec.toNat_sub_of_le (by have h := entry.stackBelow; exact h)
    have here := stack_nat entry
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := by
        intro hit
        have other : (childStack s).Contains addr := hit ▸ writeChild
        change (childStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (childStack s).base.toNat + 112 at other
        change (callerStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (callerStack s).base.toNat + 112 at own
        rw [low] at other
        rw [here] at own
        have noted := entry.stackBelow
        omega
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild)) (.inr (.inl own)) alias.symm
    exact (outside _ apart).trans (congrArg (fun memory => memory[(p.physical addr).toNat]?) memBefore)
  refine ⟨_, out, ((((run.append branchRun).append first).append second).append jump).append step,
    ⟨f.find entry abi.2.2.2 childStackFits outside metadata, resume, abi.2.1.trans sp⟩, restore, ?_, ?_,
    ⟨before, memBefore, callA0, callA1, result, ?_⟩, ?_⟩
  · exact (abi.2.2.1 2 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepLookup)
  · exact (abi.2.2.1 3 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepNode)
  · intro addr inside
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := fun hit => entry.stackSeparate addr (.inr (hit ▸ writeChild)) inside
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild))
        (.inl (.inr (.inr (.inr (.inl inside))))) alias.symm
    change (out.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [outside _ apart]
    exact lookup_byte_before_find entry memBefore inside

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

private theorem find_congr {α : Type} {l : List α} {p q : α → Bool}
    (same : ∀ i ∈ l, p i = q i) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    have first := same i (.head _)
    have rest := ih (fun j fit => same j (.tail _ fit))
    simp only [List.find?_cons, first, rest]

theorem find_result_present {p : Placement} {s before after : Machine} {base : Address}
    (entry : Entry p s base)
    (mem : before.mem = (spillMemory p s 13).mem)
    (lookupReg : before.regs.get? .x10 = some (lookup s))
    (nodeReg : before.regs.get? .x11 = some (node s))
    (returned : Discv5.CandidateFind.RISCV64.Returned p before after) :
    ∃ value, after.regs.get? .x10 = some value ∧
      (value != 0#64) = alreadyKnown (readNode (view p s) (node s)) (active p s s) := by
  let native := Discv5.Reference.CandidateFind.find (Discv5.CandidateFind.RISCV64.request p before)
    (Discv5.CandidateFind.RISCV64.slotData p before) (Discv5.CandidateFind.RISCV64.count p before)
  let pureMatch := Discv5.Reference.CandidateFind.find (incoming p s) (candidates p s) (count p s s)
  have table : Discv5.CandidateFind.RISCV64.lookup before = lookup s := by
    simp [Discv5.CandidateFind.RISCV64.lookup, lookupReg]
  have needle : Discv5.CandidateFind.RISCV64.needle before = node s := by
    simp [Discv5.CandidateFind.RISCV64.needle, nodeReg]
  have n := lookup_count_before_find entry mem lookupReg
  have findAgreement : native = pureMatch := by
    unfold native pureMatch Discv5.Reference.CandidateFind.find
    rw [n]
    apply find_congr
    intro i within
    have fits : i < capacity := Nat.lt_of_lt_of_le (List.mem_range.mp within) entry.countLimit
    unfold Discv5.Reference.CandidateFind.idMatches
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Discv5.Reference.CandidateFind.identifierSize]
    have slots (j : Nat) (fit : j < 32) :
        Discv5.CandidateFind.RISCV64.slotData p before i j = candidates p s i j := by
      unfold Discv5.CandidateFind.RISCV64.slotData candidates
      rw [table]
      apply lookup_byte_before_find entry mem
      apply table_within_lookup entry
      simpa only [BitVec.add_zero] using slot_span entry (off := 0) (n := 32) fits (by decide) j fit
    have nodes (j : Nat) (fit : j < 32) :
        Discv5.CandidateFind.RISCV64.request p before j = incoming p s j := by
      unfold Discv5.CandidateFind.RISCV64.request incoming
      rw [needle]
      have inside := node_id_contains (offset_in_region (node_id_valid entry) fit)
      change (before.mem[(p.physical (node s + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
      rw [mem, spill_preserves_input entry 13 (by decide) (.inr (.inr (.inl inside)))
        (fun stored => (entry.stableSeparate _ (.inl stored)).2.2 inside)]
      rfl
    let lhs := Discv5.Reference.byteEqual_eq_one_iff
      (Discv5.CandidateFind.RISCV64.slotData p before i) (Discv5.CandidateFind.RISCV64.request p before) 32
    let rhs := Discv5.Reference.byteEqual_eq_one_iff (candidates p s i) (incoming p s) 32
    exact ⟨fun a => rhs.mpr (fun j hj => by rw [← slots j hj, ← nodes j hj]; exact lhs.mp a j hj),
      fun a => lhs.mpr (fun j hj => by rw [slots j hj, nodes j hj]; exact rhs.mp a j hj)⟩
  have result : after.regs.get? .x10 = some ((pureMatch.map (slot s)).getD 0) := by
    unfold Discv5.CandidateFind.RISCV64.Returned Discv5.Reference.CandidateFind.result at returned
    change after.regs.get? .x10 = some ((native.map _).getD 0) at returned
    rw [findAgreement, table] at returned
    exact returned
  refine ⟨_, result, ?_⟩
  rw [← find_matches_known p s]
  change ((pureMatch.map (slot s)).getD 0 != 0#64) = pureMatch.isSome
  cases h : pureMatch with
  | none => rfl
  | some i =>
    have memRange : i ∈ List.range (count p s s) := List.mem_of_find?_eq_some h
    have fit : i < capacity := Nat.lt_of_lt_of_le (List.mem_range.mp memRange) entry.countLimit
    simpa [bne, beq_eq_false_iff_ne] using slot_nonzero entry fit

end Discv5.CandidateInsert.RISCV64
