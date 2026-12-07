import Proofs.Discv5LocalRecordARM64Run

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access offset_in)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

theorem caller_site {s : State} (entry : Entry s) (i : Site) : (callerCode s).Contains (sitePC s.pc i) :=
  offset_in entry.callerValid (by
    change 4 * i.val < 124
    have := i.isLt
    omega)

theorem copy_outside {s : State} (entry : Entry s) : ¬(callerCode s).Contains (copyPC s.pc) := by
  intro inside
  have copyNat : (copyPC s.pc).toNat = s.pc.toNat - 2656 :=
    BitVec.toNat_sub_of_le (show 2656 ≤ s.pc.toNat from entry.codeBelow)
  change s.pc.toNat ≤ (copyPC s.pc).toNat ∧ (copyPC s.pc).toNat < s.pc.toNat + 124 at inside
  rw [copyNat] at inside
  have low := entry.codeBelow
  omega

theorem copy_ne_return {s : State} (entry : Entry s) : copyPC s.pc ≠ retPC s := by
  intro eq
  apply entry.retOutside.2
  rw [← eq]
  have first := offset_in entry.copyValid (by decide : 0 < 48)
  simpa only [BitVec.add_zero] using first

private theorem sites_injective (base : Address) {i j : Site}
    (same : sitePC base i = sitePC base j) : i = j := by
  apply Fin.ext
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have low := i.isLt
  have high := j.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * i.val < 2^64),
    Nat.mod_eq_of_lt (by omega : 4 * j.val < 2^64)] at eq
  omega

theorem replay_unique {s other : State} (entry : Entry s)
    {a b : State} {left right : List Access}
    (one : Replay s.pc (retPC s) other left a)
    (two : Replay s.pc (retPC s) other right b)
    (stoppedA : ¬(callerCode s).Contains a.pc) (stoppedB : ¬(callerCode s).Contains b.pc) :
    a = b ∧ left = right := by
  induction one generalizing b right with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next i _ _ pc _ _ => exact False.elim (stoppedA (pc.symm ▸ caller_site entry i))
  | next i _ _ pc _ _ ih =>
    cases two with
    | done => exact False.elim (stoppedB (pc.symm ▸ caller_site entry i))
    | next j _ _ pc' _ tail =>
      have same := sites_injective _ (pc.symm.trans pc')
      cases same
      obtain ⟨final, trace⟩ := ih tail stoppedA stoppedB
      exact ⟨final, congrArg (List.cons _) trace⟩

theorem call_requires_room {s current : State} {trace : List Access} (entry : Entry s)
    (reached : Replay s.pc (retPC s) s trace current) (atCopy : current.pc = copyPC s.pc) : Fits s := by
  by_cases room : Fits s
  · exact room
  obtain ⟨reject, ready⟩ := short_capacity entry room
  obtain ⟨memory, sp, _, _, _⟩ := short_state s
  have saved : StackPreserved s (shortReturn s).mem := by
    rw [memory]
    exact fun _ _ => rfl
  obtain ⟨w, endRun, ret, _, _⟩ := finish entry ⟨ready.pc, ready.ready, return_frame entry ready.frame saved, sp⟩
  obtain ⟨bad, _⟩ := replay_unique entry reached (reject.append endRun)
    (atCopy.symm ▸ copy_outside entry) (ret.symm ▸ entry.retOutside.1)
  exact False.elim (copy_ne_return entry (atCopy.symm.trans ((congrArg State.pc bad).trans ret)))

theorem complete_unique {s t u : State} {trace other : Transcript} (checked : CheckedCopy)
    (entry : Entry s) (first : Completed s t trace) (second : Completed s u other) :
    t = u ∧ trace = other := by
  cases first with
  | short a retA =>
    cases second with
    | short b retB =>
      obtain ⟨same, steps⟩ := replay_unique entry a b (retA.symm ▸ entry.retOutside.1)
        (retB.symm ▸ entry.retOutside.1)
      cases steps
      exact ⟨same, rfl⟩
    | copied b pc _ _ _ _ =>
      obtain ⟨same, _⟩ := replay_unique entry b a (pc.symm ▸ copy_outside entry)
        (retA.symm ▸ entry.retOutside.1)
      exact False.elim (copy_ne_return entry (pc.symm.trans ((congrArg State.pc same).trans retA)))
  | copied a atA lrA ca tailA retA =>
    cases second with
    | short b retB =>
      obtain ⟨same, _⟩ := replay_unique entry a b (atA.symm ▸ copy_outside entry)
        (retB.symm ▸ entry.retOutside.1)
      exact False.elim (copy_ne_return entry (atA.symm.trans ((congrArg State.pc same).trans retB)))
    | copied b atB _ cb tailB retB =>
      obtain ⟨starts, heads⟩ := replay_unique entry a b (atA.symm ▸ copy_outside entry)
        (atB.symm ▸ copy_outside entry)
      cases starts
      cases heads
      have fits := call_requires_room entry a atA
      obtain ⟨expected, args⟩ := go_to_copy entry fits
      obtain ⟨same, _⟩ := replay_unique entry a expected (atA.symm ▸ copy_outside entry) (copy_outside entry)
      have valid := same.symm ▸ copy_entry entry args fits
      obtain ⟨_, _, _, _, _, _, uniq, _⟩ := checked.termination _ valid
      obtain ⟨one, ae⟩ := uniq _ _ ca
      obtain ⟨two, be⟩ := uniq _ _ cb
      have childState := one.trans two.symm
      have childTrace := ae.trans be.symm
      cases childState
      cases childTrace
      obtain ⟨last, events⟩ := replay_unique entry tailA tailB
        (retA.symm ▸ entry.retOutside.1) (retB.symm ▸ entry.retOutside.1)
      cases events
      exact ⟨last, rfl⟩

end Discv5.LocalRecord.ARM64
