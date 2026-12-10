import Proofs.Discv5ShellSendARM64LinuxRun

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline

theorem callerOutsideChild (base : Address) (i : Site) (room : 832 ≤ base.toNat)
    (upper : base.toNat + 168 ≤ 2 ^ 64) :
    sitePC base i.val ≠ childBase base := by
  intro same
  have hi := i.isLt
  have contradiction := congrArg BitVec.toNat same
  unfold sitePC childBase at contradiction
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub_of_le
    (by exact room), Nat.mod_eq_of_lt (by omega : 4 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * i.val < 2 ^ 64)] at contradiction
  change base.toNat + 4 * i.val = base.toNat - 832 at contradiction
  omega

theorem Replay.unique {c base stop initial s t trace other sent effects}
    (disjoint : ∀ i : Site, sitePC base i.val ≠ childBase base)
    (first : Replay c base stop initial trace sent s) (second : Replay c base stop initial other effects t)
    (endFirst : s.pc = stop) (endSecond : t.pc = stop) :
    s = t ∧ trace = other ∧ sent = effects := by
  induction first generalizing t other effects with
  | done u =>
    cases second with
    | done => exact ⟨rfl, rfl, rfl⟩
    | step _ _ away _ _ _ => exact (away endFirst).elim
    | child _ away _ _ => exact (away endFirst).elim
  | step a running away atA fetch rest ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ _ fetched later =>
      have sameInstr := Option.some.inj (fetch.symm.trans fetched)
      cases sameInstr
      obtain ⟨rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl⟩
    | child start _ _ _ => exact (disjoint a (atA.symm.trans start)).elim
  | child pc away doneFirst rest ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step b _ _ atB _ _ => exact (disjoint b (atB.symm.trans pc)).elim
    | child _ _ doneSecond later =>
      obtain ⟨sameState, sameTrace⟩ := doneFirst.unique doneSecond
      subst sameState
      subst sameTrace
      obtain ⟨rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl⟩

theorem finishedUnique {table socket act c initial s t trace other sent effects}
    (entry : Entry table socket act initial)
    (first : Finished c initial s trace sent) (second : Finished c initial t other effects) :
    s = t ∧ trace = other ∧ sent = effects :=
  first.1.unique (fun i => callerOutsideChild initial.pc i entry.codeRoom entry.codeValid)
    second.1 first.2 second.2

end Discv5.ShellSend.ARM64.Linux
