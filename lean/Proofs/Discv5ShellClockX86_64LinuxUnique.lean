import Proofs.Discv5ShellClockX86_64LinuxPositive

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem offsets_injective : ∀ i j : Slot, offset i = offset j → i = j := by decide +kernel

theorem pc_injective (base : Val) {i j : Slot} (h : pcAt base i = pcAt base j) : i = j := by
  apply offsets_injective
  change base + BitVec.ofNat 64 (offset i) = base + BitVec.ofNat 64 (offset j) at h
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have ib : offset i < 2^64 := by have bound := byte_within i; change offset i + width i ≤ 79 at bound; omega
  have jb : offset j < 2^64 := by have bound := byte_within j; change offset j + width j ≤ 79 at bound; omega
  simpa [Nat.mod_eq_of_lt ib, Nat.mod_eq_of_lt jb] using eq

theorem Replay.compare {r : RandomCompletion} {base stop dest : Val} {s t u : Cpu}
    {xs ys : List Observation} (left : Replay r base stop dest s xs t) (right : Replay r base stop dest s ys u) :
    (∃ rest, ys = xs ++ rest ∧ Replay r base stop dest t rest u) ∨
      (∃ rest, xs = ys ++ rest ∧ Replay r base stop dest u rest t) := by
  induction left generalizing ys u with
  | done => exact Or.inl ⟨ys, rfl, right⟩
  | ordinary i insn live running pc localStep bytes decoded retired tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .ordinary i insn live running pc localStep bytes decoded retired tail⟩
    | ordinary j insn' live' running' pc' local' bytes' decoded' retired' tail' =>
      have same : i = j := pc_injective base (pc.symm.trans pc')
      subst j
      have insnEq : insn = insn' := by rw [decoded] at decoded'; cases decoded'; rfl
      subst insn'
      have stateEq := retired.symm.trans retired'
      cases stateEq
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
    | random live' running' pc' bytes' decoded' number destination length flags tail' =>
      have same : i = trapSlot := pc_injective base (pc.symm.trans pc')
      exact False.elim (localStep same)
  | random live running pc bytes decoded number destination length flags tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .random live running pc bytes decoded number destination length flags tail⟩
    | ordinary j insn live' running' pc' local' bytes' decoded' retired' tail' =>
      have same : j = trapSlot := pc_injective base (pc'.symm.trans pc)
      exact False.elim (local' same)
    | random live' running' pc' bytes' decoded' number' destination' length' flags' tail' =>
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩

theorem child_away {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) : childBase s.rip ≠ pcAt s.rip i := by
  intro eq
  have low : (childBase s.rip).toNat = s.rip.toNat - 64 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le entry.codeRoom]
    rfl
  have high : (pcAt s.rip i).toNat = s.rip.toNat + offset i := by
    unfold pcAt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := byte_within i
    change offset i + width i ≤ 79 at bound
    have positive : ∀ i : Slot, 0 < width i := by decide +kernel
    have wp := positive i
    have valid := entry.codeValid
    change s.rip.toNat + 79 ≤ 2^64 at valid
    rw [Nat.mod_eq_of_lt (by omega : offset i < 2^64), Nat.mod_eq_of_lt (by omega : s.rip.toNat + offset i < 2^64)]
  have same := congrArg BitVec.toNat eq
  rw [low, high] at same
  have room := entry.codeRoom
  omega

theorem Replay.at_child {g : Grants} {s t u : Cpu} (entry : Entry g s) {r : RandomCompletion}
    {events : List Observation} (pc : t.rip = childBase s.rip)
    (run : Replay r s.rip (continuation s) (output s) t events u) : events = [] ∧ u = t := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary i _ _ _ atSite _ _ _ _ _ => exact False.elim ((child_away entry i) (pc.symm.trans atSite))
  | random _ _ atSite _ _ _ _ _ _ _ => exact False.elim ((child_away entry trapSlot) (pc.symm.trans atSite))

theorem Replay.at_stop {r : RandomCompletion} {base stop dest : Val} {s t : Cpu} {events : List Observation}
    (pc : s.rip = stop) (run : Replay r base stop dest s events t) : events = [] ∧ t = s := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary _ _ _ running _ _ _ _ _ _ => exact False.elim (running pc)
  | random _ running _ _ _ _ _ _ _ _ => exact False.elim (running pc)

theorem Replay.unique_child {g : Grants} {s a b c : Cpu} (entry : Entry g s)
    {r : RandomCompletion} {xs ys : List Observation}
    (left : Replay r s.rip (continuation s) (output s) a xs b)
    (right : Replay r s.rip (continuation s) (output s) a ys c)
    (bPC : b.rip = childBase s.rip) (cPC : c.rip = childBase s.rip) : b = c ∧ xs = ys := by
  rcases left.compare right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Replay.unique_stop {r : RandomCompletion} {base stop dest : Val} {a b c : Cpu} {xs ys : List Observation}
    (left : Replay r base stop dest a xs b) (right : Replay r base stop dest a ys c)
    (bPC : b.rip = stop) (cPC : c.rip = stop) : b = c ∧ xs = ys := by
  rcases left.compare right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop cPC
    exact ⟨rfl, by simpa using equal⟩


theorem Completed.unique {g : Grants} {s t u : Cpu} (entry : Entry g s)
    {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion} {r : RandomCompletion} {trace other : Transcript}
    (left : Completed s clock r t trace) (right : Completed s clock r u other) : t = u ∧ trace = other := by
  cases left with
  | returned before aPC clockRun after endPC =>
    cases right with
    | returned before' aPC' clockRun' after' endPC' =>
      obtain ⟨rfl, rfl⟩ := before.unique_child entry before' aPC aPC'
      obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) aPC (child_pc s)
      obtain ⟨canonical, canonicalEvents, _, _, unique, _, _, _⟩ := checked_child entry clock
      obtain ⟨eq1, tr1⟩ := unique _ _ clockRun
      obtain ⟨eq2, tr2⟩ := unique _ _ clockRun'
      have eq : _ := eq1.trans eq2.symm
      have traces : _ := tr1.trans tr2.symm
      subst eq
      subst traces
      obtain ⟨rfl, rfl⟩ := after.unique_stop after' endPC endPC'
      exact ⟨rfl, rfl⟩

end Discv5.ShellClock.X86_64.Linux
