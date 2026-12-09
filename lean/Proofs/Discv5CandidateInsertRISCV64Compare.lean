import Proofs.Discv5CandidateInsertRISCV64Start
import Proofs.Discv5CandidateInsertRISCV64Reference
import Proofs.Discv5CandidateInsertRISCV64ReadOnly

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem local_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (localLoan p s).Valid := by
  change ((mappedBytes (view p s) (context s) 8) + 72#64).toNat + 32 ≤ 2^64
  have fit := entry.localValid
  rw [BitVec.toNat_add, show (72#64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem node_id_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (⟨node s, 32⟩ : Region).Valid := by
  have fit := entry.nodeValid
  change (node s).toNat + 104 ≤ 2^64 at fit
  change (node s).toNat + 32 ≤ 2^64
  omega

theorem node_id_contains {s : Machine} {a : Address}
    (inside : (⟨node s, 32⟩ : Region).Contains a) : (nodeLoan s).Contains a := by
  change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 32 at inside
  change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 104
  omega

private theorem linked_equal_result {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (a : u.regs.get? .x10 = some (localId p s)) (b : u.regs.get? .x11 = some (node s))
    (n : u.regs.get? .x12 = some 32) :
    Discv5.Requirements.ByteEqual.RISCV64.referenceResult (view p u) u =
      if identifier (view p s) (localId p s) = identifier (view p s) (node s) then 1 else 0 := by
  simp only [Discv5.Requirements.ByteEqual.RISCV64.referenceResult, Discv5.Requirements.ByteEqual.RISCV64.count,
    Discv5.Model.ByteEqual.RISCV64.left, Discv5.Model.ByteEqual.RISCV64.right,
    Discv5.Model.ByteEqual.RISCV64.remaining, a, b, n, Option.getD_some]
  change Discv5.Reference.byteEqual _ _ 32 = _
  rw [compare_id]
  have sameLeft : identifier (view p u) (localId p s) = identifier (view p s) (localId p s) := by
    apply identifier_bytes.mpr
    intro j fits
    have yes : (localLoan p s).Contains (localId p s + BitVec.ofNat 64 j) := offset_in_region (local_valid entry) fits
    exact frame.inputByte entry (.inr (.inl yes)) (fun writes => (entry.stableSeparate _ writes).2.1 yes)
  have sameRight : identifier (view p u) (node s) = identifier (view p s) (node s) := by
    apply identifier_bytes.mpr
    intro j fits
    have yes := node_id_contains (offset_in_region (node_id_valid entry) fits)
    exact frame.inputByte entry (.inr (.inr (.inl yes))) (fun writes => (entry.stableSeparate _ writes).2.2 yes)
  rw [sameLeft, sameRight]

theorem compare_call {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 22 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (if identifier (view p s) (localId p s) =
        identifier (view p s) (node s) then 1 else 0) ∧
      t.mem = (spillMemory p s 13).mem ∧ (∀ i < 13, ∃ value, savedGpr t i = some value) := by
  obtain ⟨prefixTrace, v, preamble, cursor, retainedLookup, retainedNode, a, b, n, mem, savedRegs⟩ := compare_setup entry
  let u := enterChild base 48 .equal v
  have marker : (48, Callee.equal) ∈ calls := by decide +kernel
  obtain ⟨edge, f, pc, returnArg, edgeMem⟩ :=
    enter_child entry cursor.frame 21 .equal cursor.pc (-10272) rfl rfl rfl (child_halfword entry .equal)
  have untouched (r : Register) (npc : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      u.regs.get? r = v.regs.get? r := by
    exact (read_put_other _ _ _ _ pc).trans
      ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ npc))
  have argMap : u.regs.get? .x10 = some (localId p s) ∧ u.regs.get? .x11 = some (node s) ∧
      u.regs.get? .x12 = some 32 := by
    exact ⟨(untouched .x10 (by decide) (by decide) (by decide)).trans a,
      (untouched .x11 (by decide) (by decide) (by decide)).trans b,
      (untouched .x12 (by decide) (by decide) (by decide)).trans n⟩
  have sp : u.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have high := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := equal_entry entry f pc argMap.1 argMap.2.1 argMap.2.2 returnArg
    ⟨_, sp, aligned⟩ (local_valid entry) (node_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inl yes)) (fun yes => .inr (.inr (.inl (node_id_contains yes)))))
  obtain ⟨t, trace, run, done⟩ := child_terminates (base := base) checked .equal p child
  have linkKnown : link u = resumePC base 48 := by
    unfold link
    rw [show u.regs.get? .x1 = some (resumePC base 48) from returnArg]
    rfl
  change t.regs.get? .PC = some (link u) at done
  rw [linkKnown] at done
  have nonstop : childPC base .equal ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .equal, child_code_listed base .equal, ?_⟩
    change (childPC base .equal).toNat ≤ (childPC base .equal).toNat ∧
      (childPC base .equal).toNat < (childPC base .equal).toNat + 36
    omega
  have step : Replay base (link s) u trace t := by
    have joined := Replay.child .equal 48 marker pc nonstop returnArg run done (.done t)
    simpa only [List.append_nil] using joined
  obtain ⟨ret, same⟩ := compare_returns checked child run
  refine ⟨_, t, (preamble.append edge).append step, ⟨frame_equal f same, done, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same.registers .x2 rfl).trans sp
  · exact (same.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans retainedLookup)
  · exact (same.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans retainedNode)
  · rw [linked_equal_result entry f argMap.1 argMap.2.1 argMap.2.2] at ret
    exact ret
  · exact same.memory.trans (edgeMem.trans mem)
  · intro i fit
    obtain ⟨value, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 48, (same.registers .x1 rfl).trans returnArg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨value, (same.registers _ rfl).trans ((untouched _ (by decide) (by decide) (by decide)).trans val)⟩
    | _ + 13 => omega


theorem compare_call_bound {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 22 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (if identifier (view p s) (localId p s) =
        identifier (view p s) (node s) then 1 else 0) ∧
      t.mem = (spillMemory p s 13).mem ∧ (∀ i < 13, ∃ value, savedGpr t i = some value) ∧ trace.length ≤ 314 := by
  obtain ⟨prefixTrace, v, preamble, cursor, retainedLookup, retainedNode, a, b, n, mem, savedRegs, prefixLength⟩ := compare_setup_count entry
  let u := enterChild base 48 .equal v
  have marker : (48, Callee.equal) ∈ calls := by decide +kernel
  obtain ⟨edge, f, pc, returnArg, edgeMem⟩ :=
    enter_child entry cursor.frame 21 .equal cursor.pc (-10272) rfl rfl rfl (child_halfword entry .equal)
  have untouched (r : Register) (npc : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      u.regs.get? r = v.regs.get? r := by
    exact (read_put_other _ _ _ _ pc).trans
      ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ npc))
  have argMap : u.regs.get? .x10 = some (localId p s) ∧ u.regs.get? .x11 = some (node s) ∧
      u.regs.get? .x12 = some 32 := by
    exact ⟨(untouched .x10 (by decide) (by decide) (by decide)).trans a,
      (untouched .x11 (by decide) (by decide) (by decide)).trans b,
      (untouched .x12 (by decide) (by decide) (by decide)).trans n⟩
  have sp : u.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have high := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := equal_entry entry f pc argMap.1 argMap.2.1 argMap.2.2 returnArg
    ⟨_, sp, aligned⟩ (local_valid entry) (node_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inl yes)) (fun yes => .inr (.inr (.inl (node_id_contains yes)))))
  obtain ⟨t, trace, run, done⟩ := child_terminates (base := base) checked .equal p child
  have childBound : trace.length ≤ 292 := by
    cases run with
    | equal call =>
      have limit := (checked.compare.termination (view p u) u child).2 t _ call.1
      simpa [Discv5.Requirements.ByteEqual.RISCV64.retirementBudget,
        Discv5.Requirements.ByteEqual.RISCV64.count, Discv5.Model.ByteEqual.RISCV64.remaining,
        argMap.2.2] using limit
  have linkKnown : link u = resumePC base 48 := by
    unfold link
    rw [show u.regs.get? .x1 = some (resumePC base 48) from returnArg]
    rfl
  change t.regs.get? .PC = some (link u) at done
  rw [linkKnown] at done
  have nonstop : childPC base .equal ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .equal, child_code_listed base .equal, ?_⟩
    change (childPC base .equal).toNat ≤ (childPC base .equal).toNat ∧
      (childPC base .equal).toNat < (childPC base .equal).toNat + 36
    omega
  have step : Replay base (link s) u trace t := by
    have joined := Replay.child .equal 48 marker pc nonstop returnArg run done (.done t)
    simpa only [List.append_nil] using joined
  obtain ⟨ret, same⟩ := compare_returns checked child run
  refine ⟨_, t, (preamble.append edge).append step, ⟨frame_equal f same, done, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same.registers .x2 rfl).trans sp
  · exact (same.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans retainedLookup)
  · exact (same.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans retainedNode)
  · rw [linked_equal_result entry f argMap.1 argMap.2.1 argMap.2.2] at ret
    exact ret
  · exact same.memory.trans (edgeMem.trans mem)
  · intro i fit
    obtain ⟨value, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 48, (same.registers .x1 rfl).trans returnArg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨value, (same.registers _ rfl).trans ((untouched _ (by decide) (by decide) (by decide)).trans val)⟩
    | _ + 13 => omega

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

end Discv5.CandidateInsert.RISCV64
