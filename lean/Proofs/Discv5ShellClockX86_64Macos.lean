import Proofs.Discv5ShellClockX86_64MacosJoin

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem prove (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements) : Equal requirements where
  reference := by
    intro g ca ra c r s t trace entry run
    exact (completed_properties entry c r checked run).1
  abi := by
    intro g ca ra c r s t trace entry run
    have p := completed_properties entry c r checked run
    exact ⟨p.2.1, p.2.2.1, completed_saved entry c r checked run, completed_ambient entry c r checked run⟩
  memorySafety := by
    intro g ca ra c r s t trace entry run
    refine ⟨caller_granted entry c r checked run, ?_, (completed_properties entry c r checked run).2.2.2.2.1,
      (fun _ _ segment => before_prefix_granted entry c r checked run segment), ?_⟩
    · have grants := child_granted entry c r checked run
      cases run with
      | returned before pc called after stop =>
        obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
        exact ⟨childEntry s, before, pc, grants⟩
    · intro a pre before pc
      obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
      exact ⟨fun _ _ segment => child_prefix_granted entry c checked segment,
        fun _ _ done _ _ segment => after_prefix_granted entry c r checked run done segment⟩
  termination := by
    intro g ca ra c r s entry
    exact termination entry c r checked
  concurrency := by
    intro g ca ra c r s t trace entry run a b peer
    exact peer_concurrency entry c r checked run peer b
  publicTrace := by
    intro g h ca ra cb rb c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_trace leftEntry rightEntry same checked left right
  disclosure := by
    intro g h ca ra cb rb c d r q s u t v trace other leftEntry rightEntry same left right
    have l := (completed_properties leftEntry c r checked left).1.1
    have rr := (completed_properties rightEntry d q checked right).1.1
    rw [l, rr]
    have cr : clockResult c = clockResult d := by simp [clockResult, same.clock]
    rw [cr]
    split
    · rfl
    · by_cases success : r.status = 0#32
      · have other := same.success.mp success
        simp [success, other]
      · have other : q.status ≠ 0#32 := fun h => success (same.success.mpr h)
        simp [success, other]
  timing := by
    intro cost childCost divide g h ca ra cb rb c d r q s u t v trace other leftEntry rightEntry same left right
    have traces := public_trace leftEntry rightEntry same checked left right
    subst other
    exact ⟨rfl, fun samples => by rw [samples]⟩
  effects := by
    intro g ca ra c r s t trace entry run
    exact ⟨completed_ambient entry c r checked run, random_events entry c r checked run⟩
end Discv5.ShellClock.X86_64.Macos
