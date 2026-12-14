import ImportedProofs.Discv5ENRDecode.ARM64ScalarTrace

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

theorem scalarBorrow {prog : Program} {scope : BorrowScope} {s : State} {op : Instr}
    (rules : ScopedPermissions scope s.mem) (ok : Operation op)
    (fetch : prog.fetchMem s.mem s.pc = some op) (live : (replayExec op s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  refine ⟨?_, fun p h => rules.write p (scalarWrite ok live h), fun _ h => h.elim, fun _ h => h.elim⟩
  rintro p (⟨i, hi, rfl⟩ | ⟨a, ha, read, i, hi, rfl⟩)
  · exact rules.execute _ ((allPerm_true_iff _ _ _ _).mp (fetchMem_some_canExec _ _ _ _ fetch) i hi)
  · have grant := scalarAccess ok s live a ha
    simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Memory.canRead,
      Bool.and_eq_true] at grant
    exact rules.read _ ((allPerm_true_iff _ _ _ _).mp grant.1 i hi)

theorem ScalarTrace.borrowed {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | done => simp
  | next ok _ fetch tail ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · exact scalarBorrow rules ok fetch tail.live
    · exact ih (rules.transport (scalarPerm ok _)) e later

theorem ScalarTrace.firstReturn {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (outside : ¬ scope.protected out.pc) : ∀ e ∈ trace, e.pc ≠ out.pc := by
  intro e h eq
  apply outside
  rw [← eq]
  exact (run.borrowed rules e h).1 e.pc (.inl ⟨0, by decide, by simp⟩)

theorem ScalarTrace.raceFree {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) :
    ∀ e ∈ trace, ∀ tick cpu, ¬ DataRace (observedAccessEvent e) (env.event tick cpu) :=
  fun e h tick cpu => borrow_accesses_race_free _ _ _ (run.borrowed rules e h) (env.accesses tick cpu trivial)

theorem ScalarTrace.frame {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (p : BitVec 64) (outside : ¬ scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | next ok _ _ tail ih =>
    exact (ih (rules.transport (scalarPerm ok _))).trans
      (scalarOutside ok _ tail.live p fun h => outside (rules.write p (scalarWrite ok tail.live h)))

end Discv5.ENRDecode.ARM64
