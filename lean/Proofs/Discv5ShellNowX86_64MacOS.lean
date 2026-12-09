import Proofs.Discv5ShellNowX86_64MacOSConcurrency

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem reference_proof : requirements.reference := by
  intro g api c s t events entry complete
  obtain ⟨state, _⟩ := finished_unique entry c complete
  rw [state, finished_value entry c]
  rfl

theorem abi_proof : requirements.abi := by
  intro g api c s t events entry complete
  obtain ⟨state, _⟩ := finished_unique entry c complete
  rw [state]
  exact canonical_preserved entry c

theorem memory_proof : requirements.memorySafety := by
  intro g api c s t events entry complete
  obtain ⟨state, trace⟩ := finished_unique entry c complete
  rw [state, trace]
  exact ⟨trace_granted entry c, finished_frame entry c⟩

theorem termination_proof : requirements.termination := by
  intro g api c s entry
  refine ⟨finished api c s, runTrace api c s, (run_finished entry c).1, by simp [runTrace], ?_, ?_⟩
  · intro other trace done
    exact finished_unique entry c done
  · intro mid steps run
    exact run_bound entry c run

theorem publicTrace_proof : requirements.publicTrace := by
  intro left right api otherAPI c d a b af bf ta tb ea eb same fa fb
  obtain ⟨_, atrace⟩ := finished_unique ea c fa
  obtain ⟨_, bt⟩ := finished_unique eb d fb
  rw [atrace, bt]
  exact trace_public ea eb same

theorem disclosure_proof : requirements.disclosure := by
  intro left right api otherAPI c d a b af bf ta tb ea eb same fa fb
  obtain ⟨as_, _⟩ := finished_unique ea c fa
  obtain ⟨bs_, _⟩ := finished_unique eb d fb
  rw [as_, bs_, finished_value ea c, finished_value eb d, same.value]

theorem timing_proof : requirements.timing := by
  intro cost left right api otherAPI c d a b af bf ta tb ea eb same fa fb
  rw [publicTrace_proof left right api otherAPI c d a b af bf ta tb ea eb same fa fb]

theorem effects_proof : requirements.effects := by
  intro g api c s t events entry complete
  obtain ⟨state, trace⟩ := finished_unique entry c complete
  rw [state, trace, finished_value entry c, trace_shape entry c]
  simp [publicTrace, Discv5.ShellNow.System.reference]

theorem concurrency_proof : requirements.concurrency := by
  intro g api c s t events entry complete a b outside
  let patched := patch s a b
  have otherEntry : Entry g api patched := peer_entry entry a b outside
  have other := (run_finished otherEntry c).1
  have pub := peer_public entry c a b outside
  have traces : events = runTrace api c patched :=
    publicTrace_proof g g api api c c s patched t (finished api c patched) events (runTrace api c patched)
      entry otherEntry pub complete other
  have output : (finished api c patched).regs.rax = t.regs.rax :=
    (disclosure_proof g g api api c c s patched t (finished api c patched) events (runTrace api c patched)
      entry otherEntry pub complete other).symm
  have firstSP := (abi_proof g api c s t events entry complete).2.2.1
  have nextSP := finished_stack api c patched
  refine ⟨finished api c patched, ?_, output, ?_, ?_⟩
  · rw [traces]; exact other
  · rw [nextSP, firstSP]; rfl
  · intro address
    obtain ⟨state, _⟩ := finished_unique entry c complete
    rw [state]
    exact result_commutes entry c a b outside address

end Discv5.ShellNow.X86_64.MacOS
