import Proofs.Discv5ShellSendARM64LinuxScheduling

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

theorem Replay.remainder {c base stop s mid t before trace first sent}
    (apart : ∀ site : Site, sitePC base site.val ≠ childBase base)
    (firstRun : Replay c base stop s before first mid) (complete : Replay c base stop s trace sent t)
    (returned : t.pc = stop) :
    ∃ suffix io, Replay c base stop mid suffix io t ∧ trace = before ++ suffix ∧ sent = first ++ io := by
  induction firstRun generalizing t trace sent with
  | done => exact ⟨trace, sent, complete, rfl, rfl⟩
  | step site _ inside pos fetch rest ih =>
    cases complete with
    | done => exact (inside returned).elim
    | step _ _ _ _ fetched later =>
      have same := Option.some.inj (fetch.symm.trans fetched)
      cases same
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later returned
      exact ⟨suffix, io, finish, rfl, (List.append_assoc _ _ _).symm⟩
    | child childPC _ _ _ => exact (apart site (pos.symm.trans childPC)).elim
  | child childPC inside sub rest ih =>
    cases complete with
    | done => exact (inside returned).elim
    | step site _ _ pos _ _ => exact (apart site (pos.symm.trans childPC)).elim
    | child _ _ another later =>
      obtain ⟨state, events⟩ := sub.unique another
      subst state
      subst events
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later returned
      exact ⟨suffix, io, finish, (List.append_assoc _ _ _).symm, rfl⟩

private theorem Segment.length_le {base stop s mid t before done}
    (first : Segment .linux base stop s before mid) (all : Completed .linux base stop s done t) :
    before.length ≤ done.length := by
  induction first generalizing t done with
  | nil => simp
  | next live inside fetch tail ih =>
    cases all with
    | returned stop => exact (inside stop).elim
    | next live inside fetched tail =>
      have same := Option.some.inj (fetch.symm.trans fetched)
      cases same
      exact Nat.succ_le_succ (ih tail)

theorem prefixBound {table socket act c s mid t before trace sent io}
    (e : Entry table socket act s) (segment : Prefix c s mid before io) (done : Finished c s t trace sent) :
    before.length ≤ trace.length := by
  have apart : ∀ site : Site, sitePC s.pc site.val ≠ childBase s.pc :=
    fun i => callerOutsideChild s.pc i e.codeRoom e.codeValid
  cases segment with
  | caller outer =>
    obtain ⟨suffix, next, finish, eq, _⟩ := outer.remainder apart done.1 done.2
    rw [eq, List.length_append]
    omega
  | @child start mid outerTrace innerTrace io outer childPC inner =>
    obtain ⟨suffix, next, finish, eq, _⟩ := outer.remainder apart done.1 done.2
    have length : innerTrace.length ≤ suffix.length := by
      cases finish with
      | done =>
        exfalso
        apply e.returnOutside.2
        rw [← done.2, childPC]
        have h := Discv5.Bucket.ARM64.offset_in e.childCodeValid (i := 0) (by change 0 < 148; decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
        exact h
      | step site _ _ pos _ _ => exact (apart site (pos.symm.trans childPC)).elim
      | child _ _ childRun rest =>
        simp only [List.length_append, List.length_map]
        have bound := Segment.length_le inner childRun
        omega
    rw [eq]
    simp only [List.length_append, List.length_map]
    omega

end Discv5.ShellSend.ARM64.Linux
