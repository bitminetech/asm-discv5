import Proofs.Discv5OwnedKeyX86_64Grants

namespace Discv5.OwnedKey.X86_64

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

private theorem blend_length (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    (blend base sites reads).length = sites.length := by
  induction sites generalizing reads with
  | nil => rfl
  | cons i sites ih =>
    unfold blend
    split <;> simp [ih]

def fullTrace (s : Cpu) : List Access := prepareTrace s ++ scanTrace s 0 6 ++ restoreTrace s

private theorem probe_bound (s : Cpu) (i : Candidate) : (probeTrace s i).length ≤ 99 := by
  unfold probeTrace
  rw [List.length_append]
  split
  · have small : count i ≤ 9 := (by decide +kernel : ∀ j : Candidate, count j ≤ 9) i
    simp only [compareEvents, blend_length, List.length_append,
      Discv5.Model.ByteEqual.X86_64.callSites_length]
    change 3 + (6 + (9 * count i + 7) + 2) ≤ 99
    omega
  · change 3 ≤ 99
    decide

private theorem scan_bound (s : Cpu) (n index : Nat) : (scanTrace s index n).length ≤ 102 * n + 1 := by
  induction n generalizing index with
  | zero => simp [scanTrace]
  | succ n ih =>
    unfold scanTrace
    rw [List.length_append]
    have cap := probe_bound s (candidate index)
    split
    · simp; omega
    · rw [List.length_append]
      have tail := ih (index + 1)
      change (probeTrace s (candidate index)).length + (3 + (scanTrace s (index + 1) n).length) ≤ _
      omega

structure Execution (auth : Authority) (s t : Cpu) (trace : List Access) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 650
  stack : t.regs.rsp = s.regs.rsp + 8#64
  registers : saved s t
  stable : ambient t = ambient s
  result : t.regs.rax = X86_64.result s
  frame : Frame s t.mem
  grants : ∀ ev ∈ trace, Granted auth s ev
  events : trace = fullTrace s

theorem execute (callee : CheckedCompare) {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    ∃ t, Execution auth s t (fullTrace s) := by
  obtain ⟨a, front, init⟩ := prepare entry
  obtain ⟨b, search, cursor, stack, result⟩ := scan callee entry 5 0 a (by decide) init
  obtain ⟨t, tail, ret, sp, out, kept, stable, frame⟩ := restore entry cursor stack
  have run : Replay s.rip (continuation s) s (fullTrace s) t := (front.append search).append tail
  have live := (congrArg Cpu.ms stable).trans entry.running
  refine ⟨t, ⟨run, ret, live⟩, ?_, sp, kept, stable, out.trans (result.trans (result_scan s).symm), frame, ?_, rfl⟩
  · simp only [fullTrace, List.length_append]
    have head : (prepareTrace s).length = 11 := rfl
    have back : (restoreTrace s).length = 8 := rfl
    have middle := scan_bound s 6 0
    rw [head, back]
    omega
  · intro ev hit
    simp only [fullTrace, List.mem_append] at hit
    rcases hit with (earlier | middle) | later
    · exact prepare_granted entry earlier
    · exact scan_granted entry 6 0 middle
    · exact restore_granted entry later

theorem execution_of_completed (callee : CheckedCompare) {auth : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry auth s) (completed : Completed s t trace) : Execution auth s t trace := by
  obtain ⟨other, native⟩ := execute callee entry
  obtain ⟨rfl, rfl⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact native

end Discv5.OwnedKey.X86_64
