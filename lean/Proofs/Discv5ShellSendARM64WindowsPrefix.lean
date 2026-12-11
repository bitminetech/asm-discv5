import Proofs.Discv5ShellSendARM64WindowsDeterminism

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

theorem Replay.remainder {env base stop sendAPI errorAPI phase initial s t trace other sent effects final past}
    (disjoint : DistinctPC base sendAPI errorAPI)
    (first : Replay env base stop sendAPI errorAPI phase initial trace sent final s)
    (second : Replay env base stop sendAPI errorAPI phase initial other effects past t)
    (endSecond : t.pc = stop) :
    ∃ suffix io, Replay env base stop sendAPI errorAPI final s suffix io past t ∧
      other = trace ++ suffix ∧ effects = sent ++ io := by
  induction first generalizing t other effects past with
  | done => exact ⟨other, effects, second, rfl, rfl⟩
  | step a _ away atA fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step _ _ _ _ fetched later =>
      cases Option.some.inj (fetch.symm.trans fetched)
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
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
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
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
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, (List.append_assoc _ _ _).symm, rfl⟩
    | send _ _ atB _ _ _ => exact (disjoint.childSend (pc.symm.trans atB)).elim
    | getError _ _ atB _ _ => exact (disjoint.childError (pc.symm.trans atB)).elim
  | send _ away atA _ _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerSend b (atB.symm.trans atA)).elim
    | thunk name b _ _ atB _ _ => exact (disjoint.thunkSend name b (atB.symm.trans atA)).elim
    | child start _ _ _ => exact (disjoint.childSend (start.symm.trans atA)).elim
    | send _ _ _ _ _ later =>
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
  | getError _ away atA _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint.callerError b (atB.symm.trans atA)).elim
    | thunk name b _ _ atB _ _ => exact (disjoint.thunkError name b (atB.symm.trans atA)).elim
    | child start _ _ _ => exact (disjoint.childError (start.symm.trans atA)).elim
    | getError _ _ _ _ later =>
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩

private theorem childLength {base stop s mid t before done}
    (first : Segment .windows base stop s before mid) (all : Completed .windows base stop s done t) :
    before.length ≤ done.length := by
  induction first generalizing t done with
  | nil => simp
  | next live inside fetch tail ih =>
    cases all with
    | returned stop => exact (inside stop).elim
    | next live inside fetched tail =>
      cases Option.some.inj (fetch.symm.trans fetched)
      exact Nat.succ_le_succ (ih tail)

theorem prefixBound {sendAPI errorAPI table socket act env s phase mid t before trace sent io}
    (e : Entry sendAPI errorAPI table socket act s) (segment : Prefix env sendAPI errorAPI s phase mid before io)
    (done : Finished env sendAPI errorAPI s t trace sent) :
    before.length ≤ trace.length := by
  have apart := distinctPC e
  obtain ⟨_, completed, stop⟩ := done
  cases segment with
  | caller outer =>
    obtain ⟨suffix, next, finish, eq, _⟩ := outer.remainder apart completed stop
    rw [eq, List.length_append]
    omega
  | @child start mid outerTrace innerTrace io outer childPC inner =>
    obtain ⟨suffix, next, finish, eq, _⟩ := outer.remainder apart completed stop
    have length : innerTrace.length ≤ suffix.length := by
      cases finish with
      | done =>
        exfalso
        apply e.returnOutside.2
        rw [← stop, childPC]
        have h := Discv5.Bucket.ARM64.offset_in e.childCodeValid (i := 0) (by change 0 < 148; decide)
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
      | step site _ _ pos _ _ => exact (apart.callerChild site (pos.symm.trans childPC)).elim
      | thunk name site _ _ pos _ _ => exact (apart.thunkChild name site (pos.symm.trans childPC)).elim
      | child _ _ childRun rest =>
        simp only [List.length_append, List.length_map]
        have bound := childLength inner childRun
        omega
      | send _ _ pc _ _ _ => exact (apart.childSend (childPC.symm.trans pc)).elim
      | getError _ _ pc _ _ => exact (apart.childError (childPC.symm.trans pc)).elim
    rw [eq]
    simp only [List.length_append, List.length_map]
    omega

end Discv5.ShellSend.ARM64.Windows
