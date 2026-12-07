import Proofs.Discv5ReqidOutX86_64Grants

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline

theorem Replay.first_unique {base stop : Address} {s a b : Cpu} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.rip = stop) (rb : b.rip = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside ra)
  | next _ outside fetch _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other _ =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih ‹Replay _ _ _ _ _› ra rb
      exact ⟨rfl, rfl⟩

structure Execution (auth : Authority) (s t : Cpu) (trace : List Access) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 96 + (length s).toNat
  stack : t.regs.rsp = s.regs.rsp + 8#64
  registers : saved s t
  stable : ambient t = ambient s
  pointer : t.regs.rax = endPointer (destination s) (identifier s)
  bytes : RLPBytes.X86_64.readBytes t.mem (destination s) (encoded s).length = encoded s
  frame : Frame s t.mem
  grants : ∀ ev ∈ trace, Granted auth s ev
  childTrace : ∃ callStart childFinal childTrace,
    Arguments s callStart ∧ ChildArgs s callStart ∧
    RLPBytes.X86_64.Entry auth (childState s callStart) ∧
    RLPBytes.X86_64.Completed (childState s callStart) childFinal childTrace ∧
    trace = prepareTrace s ++ ([callEvent s] ++ childTrace.map adapt) ++ restoreTrace s

theorem execute (callee : RLPBytes.X86_64.EqualStatement) {auth : Authority} {s : Cpu}
    (entry : Entry auth s) : ∃ t trace, Execution auth s t trace := by
  obtain ⟨callStart, before, cursor, raw⟩ := prepare entry
  have args := child_args entry cursor raw
  have child := child_entry entry cursor raw args
  obtain ⟨after, childTrace, completed, middle, afterCursor, rsp, pointer, memory, budget⟩ :=
    checked_call callee entry cursor raw args
  obtain ⟨t, tail, ret, stack, out, kept, stable, frame, finalMem⟩ := restore entry afterCursor rsp
  let trace := prepareTrace s ++ ([callEvent s] ++ childTrace.map adapt) ++ restoreTrace s
  have run : Replay s.rip (continuation s) s trace t := (before.append middle).append tail
  have live := (congrArg Cpu.ms stable).trans entry.running
  obtain ⟨grants, _⟩ := callee.memorySafety _ _ _ _ child completed
  have encoded : RLPBytes.X86_64.readBytes t.mem (destination s) (encoded s).length = encoded s := by
    rw [finalMem, memory]
    exact read_encoded (childState s callStart).mem (destination s) (encoded s)
      (by have bound := output_nowrap entry; change (destination s).toNat + (encoded s).length < 2^64 at bound; omega)
  refine ⟨t, trace, ⟨run, ret, live⟩, ?_, stack, kept, stable, out.trans pointer, encoded, frame, ?_,
    ⟨callStart, after, childTrace, raw, args, child, completed, rfl⟩⟩
  · simp only [trace, List.length_append, List.length_map, List.length_singleton]
    have front : (prepareTrace s).length = 11 := rfl
    have back : (restoreTrace s).length = 8 := rfl
    rw [front, back]
    omega
  · intro ev hit
    simp only [trace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (inBefore | atCall | inChild) | inTail
    · exact prepare_granted entry inBefore
    · subst ev
      exact call_granted entry
    · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp inChild
      exact adapt_granted raw args e (grants e listed)
    · exact restore_granted entry inTail

theorem execution_of_completed (callee : RLPBytes.X86_64.EqualStatement)
    {auth : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry auth s) (completed : Completed s t trace) : Execution auth s t trace := by
  obtain ⟨other, events, native⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact native

end Discv5.ReqidOut.X86_64
