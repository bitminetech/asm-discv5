import Proofs.Discv5ShellClockX86_64WindowsRun

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem offsets_injective : ∀ i j : Slot, offset i = offset j → i = j := by decide +kernel

theorem pc_injective (base : Val) {i j : Slot} (h : pcAt base i = pcAt base j) : i = j := by
  apply offsets_injective
  change base + BitVec.ofNat 64 (offset i) = base + BitVec.ofNat 64 (offset j) at h
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have ib : offset i < 2^64 := by have bound := byte_within i; change offset i + width i ≤ 82 at bound; omega
  have jb : offset j < 2^64 := by have bound := byte_within j; change offset j + width j ≤ 82 at bound; omega
  simpa [Nat.mod_eq_of_lt ib, Nat.mod_eq_of_lt jb] using eq

theorem thunk_member {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) :
    (rngThunk s.rip).Contains (rngThunk s.rip).base := by
  have h := region_offset _ (entry.valid (rngThunk s.rip) (by simp)) 0 (by decide : 0 < importImage.length)
  simpa using h

theorem site_thunk {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    (i : Slot) : pcAt s.rip i ≠ (rngThunk s.rip).base := by
  intro eq
  apply entry.codeApart (text s.rip) (by simp) _ (slot_in_text entry i)
  rw [eq]
  exact thunk_member entry

theorem Replay.compare {g : Grants} {clockAPI rngAPI : Val} {initial s t u : Cpu}
    (entry : Entry g clockAPI rngAPI initial) {r : RandomCompletion} {stop : Val} {xs ys : List Observation}
    (left : Replay r rngAPI initial.rip stop (output initial) s xs t)
    (right : Replay r rngAPI initial.rip stop (output initial) s ys u) :
    (∃ rest, ys = xs ++ rest ∧ Replay r rngAPI initial.rip stop (output initial) t rest u) ∨
      (∃ rest, xs = ys ++ rest ∧ Replay r rngAPI initial.rip stop (output initial) u rest t) := by
  induction left generalizing ys u with
  | done => exact Or.inl ⟨ys, rfl, right⟩
  | ordinary i insn live running outside pc bytes decoded retired tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .ordinary i insn live running outside pc bytes decoded retired tail⟩
    | ordinary j insn' _ _ _ pc' _ decoded' retired' tail' =>
      have same : i = j := pc_injective initial.rip (pc.symm.trans pc')
      subst j
      have insnEq : insn = insn' := by rw [decoded] at decoded'; cases decoded'; rfl
      subst insn'
      have stateEq := retired.symm.trans retired'
      cases stateEq
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
    | loader _ _ _ pc' _ _ _ => exact False.elim (site_thunk entry i (pc.symm.trans pc'))
    | system _ _ atAPI _ _ => exact False.elim (outside atAPI)
  | loader live running outside pc bytes retired tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .loader live running outside pc bytes retired tail⟩
    | ordinary j _ _ _ _ pc' _ _ _ _ => exact False.elim (site_thunk entry j (pc'.symm.trans pc))
    | loader _ _ _ _ _ retired' tail' =>
      have stateEq := retired.symm.trans retired'
      cases stateEq
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
    | system _ _ atAPI _ _ => exact False.elim (outside atAPI)
  | system live running atAPI permitted tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .system live running atAPI permitted tail⟩
    | ordinary _ _ _ _ outside _ _ _ _ _ => exact False.elim (outside atAPI)
    | loader _ _ outside _ _ _ _ => exact False.elim (outside atAPI)
    | system _ _ _ _ tail' =>
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩

theorem Replay.at_stop {r : RandomCompletion} {api base stop dest : Val} {s t : Cpu} {events : List Observation}
    (pc : s.rip = stop) (run : Replay r api base stop dest s events t) : events = [] ∧ t = s := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary _ _ _ running _ _ _ _ _ _ => exact False.elim (running pc)
  | loader _ running _ _ _ _ _ => exact False.elim (running pc)
  | system _ running _ _ _ => exact False.elim (running pc)

theorem Replay.unique_stop {g : Grants} {clockAPI rngAPI : Val} {s a b c : Cpu} (entry : Entry g clockAPI rngAPI s)
    {r : RandomCompletion} {stop : Val} {xs ys : List Observation}
    (left : Replay r rngAPI s.rip stop (output s) a xs b)
    (right : Replay r rngAPI s.rip stop (output s) a ys c)
    (bPC : b.rip = stop) (cPC : c.rip = stop) : b = c ∧ xs = ys := by
  rcases left.compare entry right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Completed.unique {g : Grants} {clockAPI rngAPI : Val} {s t u : Cpu} (entry : Entry g clockAPI rngAPI s)
    {clock : Discv5.ShellNow.X86_64.Windows.Completion} {r : RandomCompletion} {trace other : Transcript}
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    (left : Completed s clockAPI rngAPI clock r t trace) (right : Completed s clockAPI rngAPI clock r u other) :
    t = u ∧ trace = other := by
  cases left with
  | returned before aPC clockRun after endPC =>
    cases right with
    | returned before' aPC' clockRun' after' endPC' =>
      obtain ⟨rfl, rfl⟩ := before.unique_stop entry before' aPC aPC'
      obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) aPC (child_pc s)
      obtain ⟨canonical, canonicalEvents, _, _, unique, _⟩ := child_checked entry clock checked
      obtain ⟨eq1, tr1⟩ := unique _ _ clockRun
      obtain ⟨eq2, tr2⟩ := unique _ _ clockRun'
      have eq := eq1.trans eq2.symm
      have traces := tr1.trans tr2.symm
      subst eq
      subst traces
      obtain ⟨rfl, rfl⟩ := after.unique_stop entry after' endPC endPC'
      exact ⟨rfl, rfl⟩

end Discv5.ShellClock.X86_64.Windows
