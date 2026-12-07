import Proofs.Discv5LookupDistancesRISCV64Grants
import Proofs.Discv5LookupDistancesRISCV64Public

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

private theorem witnessed (callee : Discv5.LogDistance.RISCV64.EqualStatement)
    {p : Placement} {base : Address} {s t : Machine} {trace : Transcript}
    (entry : Entry p s base) (done : Completed base s t trace) : Execution p base s t trace := by
  obtain ⟨result, obs, proof⟩ := run_lookup callee entry
  obtain ⟨rfl, rfl⟩ := complete_unique callee entry done proof.completed
  exact proof

private theorem reference_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.reference := by
  intro p s base t trace entry done
  exact (witnessed callee entry done).reference

private theorem abi_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.abi := by
  intro p s base t trace entry done
  have run := witnessed callee entry done
  exact ⟨run.pc, run.stack, run.saved, run.frame.stable.1⟩

private theorem memory_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.memorySafety := by
  intro p s base t trace entry done
  have run := witnessed callee entry done
  obtain ⟨child, path, main, inside, control, tail⟩ := run.traces
  refine ⟨?_, child_granted callee entry inside, run.frame.outside⟩
  intro event member
  rw [main, tail, List.mem_append, List.mem_append] at member
  rcases member with head | arithmetic | exit
  · exact entry_granted entry event head
  · exact scalar_granted entry control event arithmetic
  · exact exit_granted entry event exit

private theorem termination_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.termination := by
  intro p s base entry
  obtain ⟨t, trace, run⟩ := run_lookup callee entry
  exact ⟨t, trace, run.completed, run.length, fun _ _ done => complete_unique callee entry done run.completed⟩

private theorem body_peers {p : Placement} {s : Machine} {base : Address} {writes : List Address}
    (away : PeerWrites p base s writes) {e : Access} (grants : BodyGranted p base s e) : BodyPeers p writes e := by
  refine ⟨?_, ?_⟩
  · intro fetch own n fit contradict
    let addr := fetch.1 + BitVec.ofNat 64 n
    have here := (grants.2.1 fetch own n fit).1
    exact away (p.physical addr) contradict ⟨addr, .inl (.inl here), rfl⟩
  · intro addr width edge i fit contradict
    have inside := edge.elim (fun h => (grants.2.2.1 addr width h).2.1 i fit)
      (fun h => (grants.2.2.2 addr width h).2.1 i fit)
    exact away _ contradict ⟨_, .inr (.inr inside), rfl⟩

private theorem callee_peers {p : Placement} {s : Machine} {base : Address} {writes : List Address}
    (away : PeerWrites p base s writes) {e : Discv5.LogDistance.RISCV64.Access}
    (grants : CalleeGranted p base s e) : CalleePeers p writes e := by
  refine ⟨?_, ?_⟩
  · intro fetch own n fit contradict
    let addr := fetch.1 + BitVec.ofNat 64 n
    have here := (grants.2.1 fetch own n fit).1
    exact away (p.physical addr) contradict ⟨addr, .inl (.inr here), rfl⟩
  · intro addr edge contradict
    exact away _ contradict ⟨_, .inr (.inl (grants.2.2 addr edge).1), rfl⟩

private theorem concurrency_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.concurrency := by
  constructor
  · intro p s base t trace writes entry done away
    obtain ⟨body, inner, _⟩ := memory_contract callee p s base t trace entry done
    exact ⟨fun _ found => body_peers away (body _ found), fun _ found => callee_peers away (inner _ found)⟩
  · intro p q s u base t trace entry other args loan done
    have compatible := public_loans entry args loan
    obtain ⟨v, obs, run⟩ := run_lookup callee other
    have aligned := same_trace callee entry other compatible done run.completed
    have got := reference_contract callee p s base t trace entry done
    refine ⟨v, aligned.symm ▸ run.completed, ?_, run.frame.outside⟩
    exact run.reference.trans ((congrArg (fun (v : Address × Address) => (some v.1, some v.2)) (public_result compatible).symm).trans got.symm)

private theorem public_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.publicTrace := by
  intro p q s u base t v trace other entry next same done run
  exact same_trace callee entry next same done run

private theorem disclosure_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.disclosure := by
  intro p q s u base t v trace other entry next same done run
  have first := reference_contract callee p s base t trace entry done
  have second := reference_contract callee q u base v other next run
  have outA := (abi_contract callee p s base t trace entry done).1
  have outB := (abi_contract callee q u base v other next run).1
  exact ⟨same_trace callee entry next same done run, outA.trans ((congrArg some same.1.2.2.2).trans outB.symm),
    first.trans ((congrArg (fun (v : Address × Address) => (some v.1, some v.2)) (public_result same)).trans second.symm)⟩

private theorem timing_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.timing := by
  intro body child p q s u base t v trace other entry next same done run
  exact congrArg (traceCost body child) (same_trace callee entry next same done run)

private theorem effects_contract (callee : Discv5.LogDistance.RISCV64.EqualStatement) : requirements.effects := by
  refine ⟨?_, ?_⟩
  · intro site found
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro p s base t trace entry done
    exact (abi_contract callee p s base t trace entry done).2.2.2

theorem prove (callee : Discv5.LogDistance.RISCV64.EqualStatement) : Equal requirements :=
  ⟨reference_contract callee, abi_contract callee, memory_contract callee, termination_contract callee,
    concurrency_contract callee, public_contract callee, disclosure_contract callee, timing_contract callee,
    effects_contract callee⟩

end Discv5.LookupDistances.RISCV64
