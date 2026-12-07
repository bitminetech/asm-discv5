import Proofs.Discv5BucketARM64ABI
import Proofs.Discv5BucketARM64Public

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (writeBytes_perm)

private theorem reference_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.reference := by
  intro s t trace entry run
  obtain ⟨c, log, native, _, witness⟩ := completed_witness callee entry
  obtain ⟨rfl, _⟩ := run.1.unique witness.1 run.2 witness.2
  exact finished_result callee entry native

private theorem abi_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) : requirements.abi := by
  intro s t trace entry run
  obtain ⟨c, log, native, _, witness⟩ := completed_witness callee entry
  obtain ⟨rfl, _⟩ := run.1.unique witness.1 run.2 witness.2
  exact ⟨run.2, rfl, (after_call callee entry native).running, finished_nonvolatile callee entry native,
    finished_ambient callee entry native⟩

private theorem memory_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.memorySafety := by
  intro s t trace entry run
  obtain ⟨c, log, native, _, witness⟩ := completed_witness callee entry
  obtain ⟨rfl, rfl⟩ := run.1.unique witness.1 run.2 witness.2
  have memory := finished_memory callee entry native
  have size : (savedBytes s 6).length ≤ 96 := by rw [saved_length]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro event seen
    simp only [callTrace, List.mem_append, List.mem_map] at seen
    rcases seen with (head | ⟨seen, member, rfl⟩) | tail
    · exact head_granted entry head
    · exact log_granted entry ((callee.memorySafety _ _ _ (log_entry entry) native).1 seen member)
    · exact tail_granted entry tail
  · intro addr outside
    rw [memory]
    exact stack_prefix_outside entry size outside
  · intro addr
    rw [memory, writeBytes_perm]

private theorem termination_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.termination := by
  intro s entry
  obtain ⟨c, log, _, bound, witness⟩ := completed_witness callee entry
  have steps := witness.1.firstReturn
  refine ⟨finished s c, callTrace s log, witness, ?_, steps, ?_⟩
  · rw [callTrace_length]
    omega
  · intro other alternate returns
    exact first_return_unique alternate steps returns witness.2

private theorem disclosure_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.disclosure := by
  intro s u t v x y entry peer shared left right
  obtain ⟨localIdEq, candidateIdEq⟩ := public_ids shared
  refine ⟨public_trace callee entry peer shared left right, left.2.trans (shared.2.2.1.trans right.2.symm), ?_⟩
  have value := reference_contract callee _ _ _ entry left
  have otherValue := reference_contract callee _ _ _ peer right
  rw [value, otherValue, localIdEq, candidateIdEq]

private theorem concurrency_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.concurrency := by
  constructor
  · intro s t trace writes entry run peer ev member
    obtain ⟨fetch, _, load, store⟩ := (memory_contract callee s t trace entry run).1 ev member
    refine ⟨?_, ?_, ?_⟩
    · intro i hi written
      apply peer _ written
      rcases fetch with caller | child
      · exact .inl (caller i hi)
      · exact .inr (.inl (child i hi))
    · intro addr width read i hi written
      apply peer _ written
      rcases (load addr width read).2 with localLoan | candidateLoan | stackLoan
      · exact .inr (.inr (.inl (localLoan i hi)))
      · exact .inr (.inr (.inr (.inl (candidateLoan i hi))))
      · exact .inr (.inr (.inr (.inr (stackLoan i hi))))
    · intro addr width write i hi written
      exact peer _ written (.inr (.inr (.inr (.inr ((store addr width write).2 i hi)))))
  · intro s t trace other entry run stable peerEntry
    obtain ⟨final, observed, completed, _, _, _⟩ :=
      termination_contract callee {s with mem := other} peerEntry
    have same := disclosure_contract callee _ _ _ _ _ _ entry peerEntry (peer_public entry stable) run completed
    refine ⟨final, same.1.symm ▸ completed, same.2.2.symm, ?_⟩
    exact (memory_contract callee _ _ _ peerEntry completed).2.1

private theorem effect_contract (callee : Discv5.LogDistance.ARM64.EqualStatement) :
    requirements.effects := by
  refine ⟨?_, fun _ => rfl, callee.effects⟩
  intro i member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem verified (callee : Discv5.LogDistance.ARM64.EqualStatement) : EqualStatement := by
  refine ⟨reference_contract callee, abi_contract callee, memory_contract callee,
    termination_contract callee, concurrency_contract callee, ?_, disclosure_contract callee, ?_,
    effect_contract callee⟩
  · intro s u t v x y e1 e2 shared left right
    exact public_trace callee e1 e2 shared left right
  · intro cost s u t v x y e1 e2 shared left right
    rw [public_trace callee e1 e2 shared left right]

end Discv5.Bucket.ARM64
