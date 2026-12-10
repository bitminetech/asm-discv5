import Requirements.Discv5SetEndpointRISCV64
import Proofs.Discv5SetEndpointRISCV64ExactTrace
import Proofs.Discv5SetEndpointRISCV64NoRace
import Proofs.Discv5SetEndpointRISCV64FullStack

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem termination : requirements.termination := by
  intro p s base entry
  obtain ⟨t,trace,done,frame,result,stack,saved,raw⟩ := reference_execution entry
  have native := done.1.guarded entry
  exact ⟨t,trace,done,(completed_count_and_grants entry done).1,native,
    fun _ _ part => native.extension part done.2,
    fun _ _ part short => native.progress part done.2 short⟩

theorem reference : requirements.reference := by
  intro p s base t trace entry done
  obtain ⟨result,frame,stack,saved,raw⟩ := completed_reference entry done
  exact ⟨result,raw⟩

theorem abi : requirements.abi := by
  intro p s base t trace entry done
  obtain ⟨result,frame,stack,saved,raw⟩ := completed_reference entry done
  exact ⟨done.2,stack,saved⟩

theorem memorySafety : requirements.memorySafety := by
  intro p s base t trace entry done
  exact ⟨(completed_count_and_grants entry done).2, (completed_reference entry done).2.1.stable.2,
    fun _ _ part => completed_native_stack_bound entry done part⟩

theorem concurrency : requirements.concurrency := by
  constructor
  · intro p s base t trace u n entry done part peer byte outside
    exact completed_peer_suffix (byte := byte) entry done part outside
  · intro p q s u base other t v a b separate es eu da db
    exact completed_contexts_disjoint separate es eu da db

theorem publicTrace : requirements.publicTrace := by
  intro p q s u base t v a b es eu same da db
  exact completed_public_trace es eu same da db

theorem disclosure : requirements.disclosure := by
  intro p q s u base t v a b es eu same da db
  exact ⟨completed_public_trace es eu same da db,same_public_return es eu same da db,
    (completed_reference es da).2.1.outside,(completed_reference eu db).2.1.outside⟩

theorem timing : requirements.timing := by
  intro latency p q s u base t v a b es eu same da db
  rw [completed_public_trace es eu same da db]

theorem effects : requirements.effects :=
  fun _ _ _ _ _ entry done => (completed_reference entry done).2.1.stable.1

theorem native_safety_for_every_prefix {p : Placement} {s t u : Machine} {base : Address}
    {n : Nat} {trace : List Event} (entry : Entry p s base)
    (done : Completed p base s t trace) (before : NativeRun (link s) s n u) :
    ∃ suffix, suffix = trace.drop n ∧ ObservedNativeRun base (link s) u suffix t ∧
      ∀ event ∈ suffix, EventGranted p s base event := by
  refine ⟨trace.drop n,rfl,(done.1.exactObservations entry).remaining done.2 before,?_⟩
  intro e member
  exact (completed_count_and_grants entry done).2 e (List.mem_of_mem_drop member)

end Discv5.SetEndpoint.RISCV64
