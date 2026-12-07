import Equal.Discv5CopyARM64
import Proofs.Discv5EntrySetARM64Bound
import Proofs.Discv5EntrySetARM64Deterministic
import Proofs.Discv5EntrySetARM64Effects
import Proofs.Discv5EntrySetARM64Footprint
import Proofs.Discv5EntrySetARM64Public
import Proofs.Discv5EntrySetARM64Result

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

private theorem recovered {s t : State} {events : List Event} (entry : Entry s)
    (complete : Completed s t events) : Run s t events := by
  obtain ⟨u, trace, run⟩ := executed _root_.ARM64.discv5_copy.equal entry
  obtain ⟨rfl, rfl⟩ := completed_unique entry run.completed complete
  exact run

private theorem public_events {s u t v : State} {events other : List Event}
    (es : Entry s) (eu : Entry u) (same : SamePublic s u)
    (first : Completed s t events) (second : Completed u v other) : events = other :=
  (recovered es first).trace.trans ((same_public_retirement same).trans (recovered eu second).trace.symm)

theorem _root_.ARM64.discv5_entry_set.equal : Equal requirements := by
  constructor
  · intro s t events entry done
    exact run_result entry (recovered entry done)
  · intro s t events entry done
    have run := recovered entry done
    exact ⟨done.2.2, done.2.1, run.stack, run.kept⟩
  · intro s t events entry done
    have run := recovered entry done
    refine ⟨?_, run.frame.perms⟩
    rw [run.trace]
    exact (body_grant entry).append (final_grant entry _)
  · intro s entry
    obtain ⟨t, trace, run⟩ := executed _root_.ARM64.discv5_copy.equal entry
    exact ⟨t, trace, run.completed, run.trace.symm ▸ retirement_bound entry,
      fun _ _ other => (completed_unique entry other run.completed)⟩
  · intro s u t events es eu same _ done
    obtain ⟨v, other, run⟩ := executed _root_.ARM64.discv5_copy.equal eu
    exact ⟨v, (public_events es eu same done run.completed).symm ▸ run.completed, run_result eu run⟩
  · intro s u t v events other es eu same first second
    exact public_events es eu same first second
  · intro s u t v events other es eu same first second
    have left := recovered es first
    have right := recovered eu second
    have output := (same_public_outcome same).2.2
    refine ⟨public_events es eu same first second, left.code.trans ((congrArg returnCode output).trans right.code.symm), ?_⟩
    have ss : stack s = stack u := by simp only [stack, same.2.1]
    have st : table s = table u := by simp only [table, countAddress, same.2.2.2.1]
    exact fun a above outside => ⟨left.frame.outside a above outside,
      right.frame.outside a (ss ▸ above) (st ▸ outside)⟩
  · intro charge s u t v events other es eu same first second
    exact congrArg (publicCost charge) (public_events es eu same first second)
  · intro s t events entry done
    have run := recovered entry done
    have unchanged := replay_other done.1 (run.trace.symm ▸ retirement_copy_sites s _)
    change (t.vregs, t.tpidrEl0, t.fpsr, t.brk, t.fs, t.oracleIdx, t.exclFails, t.trace) =
      (s.vregs, s.tpidrEl0, s.fpsr, s.brk, s.fs, s.oracleIdx, s.exclFails, s.trace) at unchanged
    simpa only [Prod.mk.injEq] using unchanged

end Discv5.EntrySet.ARM64
