import Requirements.Discv5ShellSendARM64Windows
import Proofs.Discv5ShellSendARM64WindowsThunk

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

structure DistinctPC (base sendAPI errorAPI : Address) : Prop where
  callerChild : ∀ i : Site, sitePC base i.val ≠ childBase base
  callerThunk : ∀ (i : Site) name (j : Fin 3), sitePC base i.val ≠ sitePC (thunkPC base name) j.val
  callerSend : ∀ i : Site, sitePC base i.val ≠ sendAPI
  callerError : ∀ i : Site, sitePC base i.val ≠ errorAPI
  thunkChild : ∀ name (i : Fin 3), sitePC (thunkPC base name) i.val ≠ childBase base
  thunkOther : ∀ name other (i j : Fin 3), name ≠ other →
    sitePC (thunkPC base name) i.val ≠ sitePC (thunkPC base other) j.val
  thunkSend : ∀ name (i : Fin 3), sitePC (thunkPC base name) i.val ≠ sendAPI
  thunkError : ∀ name (i : Fin 3), sitePC (thunkPC base name) i.val ≠ errorAPI
  childSend : childBase base ≠ sendAPI
  childError : childBase base ≠ errorAPI
  differentAPIs : sendAPI ≠ errorAPI

theorem callerOutsideChild (base : Address) (i : Site) (room : 832 ≤ base.toNat)
    (upper : base.toNat + 172 ≤ 2 ^ 64) :
    sitePC base i.val ≠ childBase base := by
  intro same
  have hi := i.isLt
  have unequal := congrArg BitVec.toNat same
  unfold sitePC childBase at unequal
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub_of_le
    (by exact room), Nat.mod_eq_of_lt (by omega : 4 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * i.val < 2 ^ 64)] at unequal
  change base.toNat + 4 * i.val = base.toNat - 832 at unequal
  omega

theorem distinctPC {sendAPI errorAPI table socket act s}
    (entry : Entry sendAPI errorAPI table socket act s) : DistinctPC s.pc sendAPI errorAPI := by
  have callerInside (i : Site) : (code s).Contains (sitePC s.pc i.val) := by
    apply offset_in entry.codeValid
    change 4 * i.val < 172
    have := i.isLt
    omega
  have childInside : (childCode s).Contains (childBase s.pc) := by
    have h := offset_in entry.childCodeValid (i := 0) (by change 0 < 148; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  let region (name : Import) : Region := ⟨thunkPC s.pc name, 12⟩
  have rmem (name : Import) : region name ∈ imports s.pc := by
    cases name <;> simp [region, imports, thunkPC]
  have thunkInside (name : Import) (i : Fin 3) :
      (region name).Contains (sitePC (thunkPC s.pc name) i.val) := by
    apply offset_in (entry.importValid _ (rmem name))
    change 4 * i.val < 12
    have := i.isLt
    omega
  have api (r : Region) (h : r ∈ code s :: childCode s :: imports s.pc) {p : Address} (inside : r.Contains p) :
      p ≠ sendAPI ∧ p ≠ errorAPI := by
    rcases entry.importAPIOutside r h with ⟨send, error⟩
    constructor
    · intro equal; exact send (equal ▸ inside)
    · intro equal; exact error (equal ▸ inside)
  refine ⟨fun i => callerOutsideChild _ i entry.codeRoom entry.codeValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    entry.distinctAPIs⟩
  · intro i name j same
    exact (entry.importCodeApart _ (rmem name)).1 _ (thunkInside name j) (same ▸ callerInside i)
  · intro i
    exact (api (code s) (by simp) (callerInside i)).1
  · intro i
    exact (api (code s) (by simp) (callerInside i)).2
  · intro name i same
    exact (entry.importCodeApart _ (rmem name)).2 _ (thunkInside name i) (same.symm ▸ childInside)
  · intro name other i j diff same
    have separated : ∀ (a b : Fin 3), sitePC (sendThunk s.pc) a.val ≠ sitePC (errorThunk s.pc) b.val := by
      intro a b collision
      have reduced : (3136#64 + BitVec.ofNat 64 (4 * a.val)) =
          (3112#64 + BitVec.ofNat 64 (4 * b.val)) := by
        have ordered := collision
        unfold sitePC sendThunk errorThunk at ordered
        simp only [BitVec.add_assoc] at ordered
        have c := congrArg (fun value : Address => value - s.pc) ordered
        dsimp only at c
        rw [BitVec.add_comm s.pc, BitVec.add_comm s.pc, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at c
        exact c
      exact (show ∀ a b : Fin 3,
          3136#64 + BitVec.ofNat 64 (4 * a.val) ≠ 3112#64 + BitVec.ofNat 64 (4 * b.val) by
        decide +kernel) a b reduced
    cases name <;> cases other
    · exact diff rfl
    · exact separated i j same
    · exact separated j i same.symm
    · exact diff rfl
  · intro name i
    exact (api _ (by simp [rmem name]) (thunkInside name i)).1
  · intro name i
    exact (api _ (by simp [rmem name]) (thunkInside name i)).2
  · exact (api (childCode s) (by simp) childInside).1
  · exact (api (childCode s) (by simp) childInside).2

theorem Replay.unique {env base stop sendAPI errorAPI phase initial s t trace other sent effects final past}
    (disjoint : DistinctPC base sendAPI errorAPI)
    (first : Replay env base stop sendAPI errorAPI phase initial trace sent final s)
    (second : Replay env base stop sendAPI errorAPI phase initial other effects past t)
    (endFirst : s.pc = stop) (endSecond : t.pc = stop) :
    s = t ∧ trace = other ∧ sent = effects ∧ final = past := by
  induction first generalizing t other effects past with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl, rfl, rfl⟩
    | step _ _ away _ _ _ => exact (away endFirst).elim
    | thunk _ _ _ away _ _ _ => exact (away endFirst).elim
    | child _ away _ _ => exact (away endFirst).elim
    | send _ away _ _ _ _ => exact (away endFirst).elim
    | getError _ away _ _ _ => exact (away endFirst).elim
  | step a _ away atA fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step _ _ _ _ fetched later =>
      cases Option.some.inj (fetch.symm.trans fetched)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | thunk name b _ _ atB _ _ => exact (disjoint.callerThunk a name b (atA.symm.trans atB)).elim
    | child start _ _ _ => exact (disjoint.callerChild a (atA.symm.trans start)).elim
    | send _ _ atB _ _ _ => exact (disjoint.callerSend a (atA.symm.trans atB)).elim
    | getError _ _ atB _ _ => exact (disjoint.callerError a (atA.symm.trans atB)).elim
  | thunk name a _ away atA fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerThunk b name a (atB.symm.trans atA)).elim
    | thunk other b _ _ atB fetched later =>
      have same : name = other := by
        by_cases h : name = other
        · exact h
        · exact (disjoint.thunkOther name other a b h (atA.symm.trans atB)).elim
      subst other
      cases Option.some.inj (fetch.symm.trans fetched)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | child start _ _ _ => exact (disjoint.thunkChild name a (atA.symm.trans start)).elim
    | send _ _ atB _ _ _ => exact (disjoint.thunkSend name a (atA.symm.trans atB)).elim
    | getError _ _ atB _ _ => exact (disjoint.thunkError name a (atA.symm.trans atB)).elim
  | child pc away doneFirst _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerChild b (atB.symm.trans pc)).elim
    | thunk name b _ _ atB _ _ => exact (disjoint.thunkChild name b (atB.symm.trans pc)).elim
    | child _ _ doneSecond later =>
      obtain ⟨rfl, rfl⟩ := doneFirst.unique doneSecond
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | send _ _ atB _ _ _ => exact (disjoint.childSend (pc.symm.trans atB)).elim
    | getError _ _ atB _ _ => exact (disjoint.childError (pc.symm.trans atB)).elim
  | send _ away atA _ _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerSend b (atB.symm.trans atA)).elim
    | thunk name b _ _ atB _ _ => exact (disjoint.thunkSend name b (atB.symm.trans atA)).elim
    | child start _ _ _ => exact (disjoint.childSend (start.symm.trans atA)).elim
    | send _ _ _ _ _ later =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
  | getError _ away atA _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerError b (atB.symm.trans atA)).elim
    | thunk name b _ _ atB _ _ => exact (disjoint.thunkError name b (atB.symm.trans atA)).elim
    | child start _ _ _ => exact (disjoint.childError (start.symm.trans atA)).elim
    | getError _ _ _ _ later =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem finishedUnique {sendAPI errorAPI table socket act env initial s t trace other sent effects}
    (entry : Entry sendAPI errorAPI table socket act initial)
    (first : Finished env sendAPI errorAPI initial s trace sent)
    (second : Finished env sendAPI errorAPI initial t other effects) :
    s = t ∧ trace = other ∧ sent = effects := by
  obtain ⟨_, left, atLeft⟩ := first
  obtain ⟨_, right, atRight⟩ := second
  obtain ⟨same, trace, effects, _⟩ := left.unique (distinctPC entry) right atLeft atRight
  exact ⟨same, trace, effects⟩

end Discv5.ShellSend.ARM64.Windows
