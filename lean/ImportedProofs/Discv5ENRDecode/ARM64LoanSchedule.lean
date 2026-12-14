import ImportedProofs.Discv5ENRDecode.ARM64LoanStep
import ImportedProofs.Discv5HashARM64.Fetch

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

/-- Replay every retirement with actual physical permissions under arbitrary
    interference respecting the public borrow, including the first fetch.
    The same instruction observations hold for all such schedules. -/
theorem ScalarTrace.schedule {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (loan : MemoryLoan scope s.mem actual.mem) :
    ∃ final, ScheduledPath prog env tick actual trace final ∧
      CPUProjection out = CPUProjection final ∧ MemoryLoan scope out.mem final.mem := by
  induction run generalizing actual tick with
  | done => exact ⟨actual, .nil _ _, cpu, loan⟩
  | @next s out op trace ok live fetched tail ih =>
    let advanced := env.advance tick actual
    have pcpu : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have current : MemoryLoan scope s.mem advanced.mem := loan.peer (env.cells tick actual trivial)
    have pc : advanced.pc = s.pc := (congrArg State.pc pcpu).symm
    have fetch : prog.fetchMem advanced.mem advanced.pc = some op := by
      rw [pc]
      exact scalarFetch fetched (fun p x => current.executable p (rules.execute p x) x)
    obtain ⟨regs, global⟩ := current.project rules pcpu ok tail.live
    have next := current.after pcpu ok tail.live regs
    have running : advanced.status = .Running := (congrArg State.status pcpu).symm.trans live
    have runNext : (replayExec op advanced).status = .Running := (congrArg State.status regs).symm.trans tail.live
    have grant := scalarBorrow rules ok fetched tail.live
    have observed := observation_of_cpu_projections op s advanced pcpu regs
    rw [observed] at grant ⊢
    have safe := borrow_accesses_race_free _ _ _ grant (env.accesses tick actual trivial)
    have frame (p : BitVec 64) (outside : ¬ scope.exclusive p) :=
      scalarOutside ok advanced runNext p (fun write => outside (grant.2.1 p write))
    obtain ⟨final, rest, finalCPU, memory⟩ :=
      ih (rules.transport (scalarPerm ok _)) (tick + 1) _ regs next
    exact ⟨final, .step running fetch global safe frame (scalarPerm ok _) rest, finalCPU, memory⟩

theorem ScalarTrace.initialized {prog s trace out} (run : ScalarTrace prog s trace out)
    (p : BitVec 64) (ready : s.mem.isLazyFree p = false ∨ ∃ e ∈ trace, (observedAccessEvent e).writes p) :
    out.mem.isLazyFree p = false := by
  induction run with
  | done => simpa using ready
  | @next s out op trace ok live fetched tail ih =>
    apply ih
    have first : s.mem.isLazyFree p = false ∨ (observedAccessEvent (instructionObservation op s)).writes p ∨
        ∃ e ∈ trace, (observedAccessEvent e).writes p := by
      simpa only [List.mem_cons, or_and_right, exists_or, exists_eq_left] using ready
    rcases or_assoc.mpr first with here | later
    · left
      cases ok with
      | localStep allowed =>
        exact replayExec_eager_of_class s op p (cryptoReplayClass op allowed) tail.live
          (here.imp id (fun h => (observationWrites_iff _ _).mpr h))
      | call =>
        exact here.elim id fun h => by
          obtain ⟨a, member, _⟩ := h
          simp [instructionObservation, dataAccesses] at member
      | pure effect =>
        have mem : (replayExec op s).mem = s.mem := effect.keepsMemory s
        rw [mem]
        exact here.elim id fun h => by
          obtain ⟨a, member, _⟩ := h
          simp [instructionObservation, effect.noAccess] at member
    · exact .inr later

end Discv5.ENRDecode.ARM64
