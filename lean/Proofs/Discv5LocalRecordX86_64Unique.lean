import Proofs.Discv5LocalRecordX86_64Run

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def BodyExit (s : Cpu) (p : Address) : Prop :=
  p = continuation s ∨ ¬(callerCode s).Contains p

theorem fetch_outside {g : Grants} {s u : Cpu} (entry : Entry g s)
    (away : ¬(callerCode s).Contains u.rip) : fetch s.rip u = none := by
  unfold fetch
  have invalid : (u.rip - s.rip).toNat ∉ offsets := by
    intro hit
    have inside : ∀ off ∈ offsets, off < 95 := by decide +kernel
    have h := offset_in (entry.codeValid (callerCode s) (by simp [textRegions])) (inside _ hit)
    have address : s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat = u.rip := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact away (address ▸ h)
  rw [if_neg invalid]

theorem replay_unique {g : Grants} {s initial : Cpu} (entry : Entry g s)
    {a b : Cpu} {left right : List Access}
    (one : Replay s.rip (continuation s) initial left a)
    (two : Replay s.rip (continuation s) initial right b)
    (stoppedA : BodyExit s a.rip) (stoppedB : BodyExit s b.rip) : a = b ∧ left = right := by
  induction one generalizing b right with
  | done current =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next _ internal fetched _ =>
      rcases stoppedA with atReturn | outside
      · exact False.elim (internal atReturn)
      · rw [fetch_outside entry outside] at fetched
        contradiction
  | next live internal fetched tail ih =>
    cases two with
    | done =>
      rcases stoppedB with atReturn | outside
      · exact False.elim (internal atReturn)
      · rw [fetch_outside entry outside] at fetched
        contradiction
    | next _ _ other rest =>
      rw [fetched] at other
      obtain rfl := Option.some.inj other
      obtain ⟨same, events⟩ := ih rest stoppedA stoppedB
      exact ⟨same, congrArg (List.cons _) events⟩

theorem replay_to {g : Grants} {s initial : Cpu} (entry : Entry g s)
    {a b : Cpu} {left right : List Access} {stop : Address}
    (one : Replay s.rip (continuation s) initial left a)
    (two : Replay s.rip (continuation s) initial right b)
    (atA : a.rip = stop) (atB : b.rip = stop) (outside : BodyExit s stop) :
    a = b ∧ left = right :=
  replay_unique entry one two (atA.symm ▸ outside) (atB.symm ▸ outside)

theorem copy_outside {g : Grants} {s : Cpu} (entry : Entry g s) :
    ¬(callerCode s).Contains (copyPC s.rip) := by
  intro h
  have lower := entry.codeBelow
  have target : (copyPC s.rip).toNat = s.rip.toNat - 2528 := BitVec.toNat_sub_of_le lower
  change s.rip.toNat ≤ (copyPC s.rip).toNat ∧ (copyPC s.rip).toNat < s.rip.toNat + 95 at h
  omega

theorem copy_ne_return {g : Grants} {s : Cpu} (entry : Entry g s) : copyPC s.rip ≠ continuation s := by
  intro eq
  apply entry.retOutside (copyCode s) (by simp [textRegions])
  rw [← eq]
  have inside := offset_in (entry.codeValid (copyCode s) (by simp [textRegions])) (by decide : 0 < 9)
  simpa only [BitVec.add_zero] using inside

theorem complete_unique {g : Grants} {s t u : Cpu} {trace other : Transcript}
    (entry : Entry g s) (first : Completed s t trace) (second : Completed s u other) :
    t = u ∧ trace = other := by
  cases first with
  | short a retA =>
    cases second with
    | short b retB =>
      obtain ⟨same, events⟩ := replay_to entry a b retA retB (.inl rfl)
      cases events
      exact ⟨same, rfl⟩
    | copied b pc _ _ _ _ =>
      obtain ⟨same, _⟩ := replay_unique entry b a (.inr (pc.symm ▸ copy_outside entry)) (.inl retA)
      exact False.elim (copy_ne_return entry (pc.symm.trans ((congrArg Cpu.rip same).trans retA)))
  | copied a atA _ ca tailA retA =>
    cases second with
    | short b retB =>
      obtain ⟨same, _⟩ := replay_unique entry a b (.inr (atA.symm ▸ copy_outside entry)) (.inl retB)
      exact False.elim (copy_ne_return entry (atA.symm.trans ((congrArg Cpu.rip same).trans retB)))
    | copied b atB _ cb tailB retB =>
      obtain ⟨rfl, rfl⟩ := replay_to entry a b atA atB (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := Discv5.Copy.X86_64.Retires.unique ca.1 cb.1 ca.2 cb.2
      obtain ⟨rfl, rfl⟩ := replay_to entry tailA tailB retA retB (.inl rfl)
      exact ⟨rfl, rfl⟩

theorem trace_exact {g : Grants} {s t : Cpu} {trace : Transcript} (copy : CheckedCopy) (entry : Entry g s)
    (actual : Completed s t trace) : trace = expectedTrace s := by
  obtain ⟨_, expected, _⟩ := run copy entry
  exact (complete_unique entry actual expected).2

theorem checked_contract {g : Grants} {s t : Cpu} {trace : Transcript} (copy : CheckedCopy) (entry : Entry g s)
    (actual : Completed s t trace) :
    Result s t ∧ AuthorityFrame s t.mem ∧ t.ms = none ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧ keptEffects t = keptEffects s ∧
      t.oracle.bits = s.oracle.bits := by
  obtain ⟨_, expected, _, facts⟩ := run copy entry
  obtain ⟨rfl, _⟩ := complete_unique entry actual expected
  exact facts

end Discv5.LocalRecord.X86_64
