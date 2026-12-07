import Proofs.Discv5ReqidOutRISCV64Grants

noncomputable section

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.Copy.RISCV64 (outputMemory outputMemory_get)

structure Execution (p : Placement) (s : Machine) (base : Address) (t : Machine) (trace : List Access) : Prop where
  completed : Completed base s t trace
  bound : trace.length ≤ 115 + 7 * (length p s).toNat
  frame : Frame p s t
  stack : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  pointer : t.regs.get? .x10 = some (endPointer (destination s) (identifier p s))
  bytes : ∀ i < (encoded p s).length,
    (view p t).byteAt (destination s + BitVec.ofNat 64 i) = (encoded p s)[i]!
  grants : ∀ ev ∈ trace, Granted p s base ev
  childTrace : ∃ callStart childFinal childTrace,
    Cursor p s base 20 callStart ∧ Arguments p s callStart ∧ ChildArgs p s base callStart ∧
    RLPBytes.RISCV64.Entry (layout p) (childState base callStart) (target base) ∧
    RLPBytes.RISCV64.Completed (layout p) (target base) (childState base callStart) childFinal childTrace ∧
    trace = prepareTrace s base ++ ([event base 20] ++ childTrace.map childAccess) ++ exitTrace s base

theorem run_wrapper (callee : RLPBytes.RISCV64.EqualStatement) {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : ∃ t trace, Execution p s base t trace := by
  obtain ⟨callStart, before, cursor, raw⟩ := prepare entry
  have args := child_args entry cursor raw
  have childEntry := childEntry entry cursor raw args
  obtain ⟨after, childTrace, completed, middle, childFrame, pc, sp, pointer, memory, spills, budget⟩ :=
    checked_call callee entry cursor raw args
  obtain ⟨t, tail, frame, ret, out, stack, saved, finalMem⟩ := exit_reqid_out entry childFrame pc sp spills
  let trace := prepareTrace s base ++ ([event base 20] ++ childTrace.map childAccess) ++ exitTrace s base
  have whole : Replay base (link s) s trace t := (before.raw.append middle).append tail.raw
  obtain ⟨grants, _, _⟩ := callee.memorySafety (layout p) _ (target base) _ _ childEntry completed
  refine ⟨t, trace, ⟨whole, ret⟩, ?_, frame, stack, saved, out.trans pointer, ?_, ?_,
    ⟨callStart, after, childTrace, cursor, raw, args, childEntry, completed, rfl⟩⟩
  · simp only [trace, List.length_append, List.length_map, List.length_singleton]
    have front : (prepareTrace s base).length = 20 := rfl
    have back : (exitTrace s base).length = 15 := rfl
    rw [front, back]
    omega
  · intro i hi
    have distinct (j k : Nat) (hj : j < (encoded p s).length) (hk : k < (encoded p s).length)
        (neq : j ≠ k) :
        (layout p).physical (destination s + BitVec.ofNat 64 j) ≠
          (layout p).physical (destination s + BitVec.ofNat 64 k) := by
      intro same
      have va := entry.platform.outputDistinct _ _ (output_byte entry j hj) (output_byte entry k hk) same
      have indexEq := congrArg BitVec.toNat ((BitVec.add_right_inj (destination s)).mp va)
      have capacity := output_nowrap entry
      change (destination s).toNat + (encoded p s).length < 2^64 at capacity
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega : k < 2^64)] at indexEq
      exact neq indexEq
    let pa := p.physical (destination s + BitVec.ofNat 64 i)
    have output : (outputMemory (layout p) (childState base callStart) (destination s) (encoded p s)).mem[pa.toNat]? =
        some (encoded p s)[i] :=
      outputMemory_get (layout p) (childState base callStart) (destination s) (encoded p s) i hi distinct
    change (t.mem[pa.toNat]?).getD 0 = _
    rw [finalMem, memory, output]
    exact (getElem!_pos (encoded p s) i hi).symm
  · intro ev hit
    simp only [trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (earlier | atCall | inChild) | later
    · exact prepare_granted entry earlier
    · subst ev
      exact call_granted entry
    · obtain ⟨observed, inside, rfl⟩ := List.mem_map.mp inChild
      exact adapt_granted entry args completed observed inside (grants observed inside)
    · exact restore_granted entry later

theorem execution_of_completed (callee : RLPBytes.RISCV64.EqualStatement)
    {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (completed : Completed base s t trace) : Execution p s base t trace := by
  obtain ⟨other, events, run⟩ := run_wrapper callee entry
  obtain ⟨rfl, rfl⟩ := completed.1.unique entry run.completed.1 completed.2 run.completed.2
  exact run

theorem physical_outside {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (run : Execution p s base t trace) {physical : Address} (outside : ¬PhysicalOutputOrStack p s physical) :
    t.mem[physical.toNat]? = s.mem[physical.toNat]? :=
  run.frame.outside physical (fun ⟨a, hit, equal⟩ =>
    outside ⟨a, hit.elim Or.inr Or.inl, equal.symm⟩)

end Discv5.ReqidOut.RISCV64
