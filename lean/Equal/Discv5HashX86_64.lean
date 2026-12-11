import Requirements.Discv5HashX86_64

namespace X86_64.discv5_hash

open X86 Crypto.Baseline Discv5.Hash.X86_64
open Crypto.X86_64 (ReportedAccess)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ entry run
    have r := (Runs.result entry run).1
    exact ⟨r.status, r.digest⟩
  · intro _ _ _ _ _ _ _ _ _ _ entry run
    have r := (Runs.result entry run).1
    exact ⟨r.link, r.stack, r.saved, r.platform⟩
  · intro _ _ _ _ _ _ _ _ _ _ entry run
    refine ⟨Completed.frame entry run, ?_⟩
    intro e member
    have grants := (Runs.result entry run).2 _ member
    exact ⟨grants, fun p read => entry.readable p (grants.1 p read),
      fun p write => entry.writable p (grants.2.1 p write)⟩
  · constructor
    · intro base sha keccak _ _ s n _ entry
      obtain ⟨out, events, run, r, _⟩ := canonical_execution entry (noPeer (scope s n base sha keccak)) 0
      exact ⟨out, events, run, r.running, r.link, run.bound entry.countBound⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ a b
      exact Runs.unique a b
  · intro base sha keccak _ _ s serial n _ events entry done
    refine ⟨?_, ?_⟩
    · intro e member peer permitted
      exact borrow_accesses_race_free _ _ _ ((Runs.result entry done).2 _ member) permitted
    · intro env tick
      obtain ⟨out, child, run, r, _⟩ := canonical_execution entry env tick
      have same := (Runs.sameTrace done run ⟨rfl,rfl,rfl,rfl,rfl⟩).1
      subst child
      exact ⟨out, run, ⟨r.link, r.stack, r.saved, r.platform⟩, ⟨r.status, r.digest⟩, r.running⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ agree left right
    exact (Runs.sameTrace left right agree).2
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftEntry rightEntry select input left right
    rw [(Runs.result leftEntry left).1.digest, (Runs.result rightEntry right).1.digest, select, input]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ agree left right
    rw [(Runs.sameTrace left right agree).2]
  · intro _ _ _ _ _ _ _ _ _ _ entry run
    have h := Runs.result entry run
    exact ⟨h.1.platform, fun e member p => ⟨(h.2 e member).2.2.1 p, (h.2 e member).2.2.2 p⟩⟩

end X86_64.discv5_hash
