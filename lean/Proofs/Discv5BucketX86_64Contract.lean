import Proofs.Discv5BucketX86_64Public

set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

private theorem result_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.reference := by
  intro a s t trace entry run
  obtain ⟨c, log, inner, _, witness⟩ := completion callee entry
  obtain ⟨rfl, _⟩ := run.1.unique witness.1 run.2 witness.2
  exact finished_value callee entry inner

private theorem abi_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.abi := by
  intro a s t trace entry run
  obtain ⟨c, log, inner, _, witness⟩ := completion callee entry
  obtain ⟨rfl, _⟩ := run.1.unique witness.1 run.2 witness.2
  exact ⟨run.2, (after_call callee entry inner).running, rfl, finished_frame callee entry inner⟩

private theorem memory_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.memorySafety := by
  intro a s t trace entry run
  obtain ⟨c, log, inner, _, witness⟩ := completion callee entry
  obtain ⟨rfl, rfl⟩ := run.1.unique witness.1 run.2 witness.2
  refine ⟨?_, ?_⟩
  · intro event seen
    simp only [callTrace, List.mem_append, List.mem_map] at seen
    rcases seen with (head | ⟨child, member, rfl⟩) | tail
    · exact head_granted entry head
    · exact log_granted ((callee.memorySafety _ _ _ _ (log_entry entry) inner).1 child member)
    · exact tail_granted entry tail
  · intro addr apart
    have same : (finished s c).mem = callMemory s := (after_call callee entry inner).memory
    rw [same]
    exact call_memory_outside entry apart

private theorem termination_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.termination := by
  intro a s entry
  obtain ⟨c, log, _, bound, witness⟩ := completion callee entry
  refine ⟨finished s c, callTrace s log, witness, ?_, ?_, ?_⟩
  · rw [total_length]
    omega
  · intro u events run
    exact run.1.unique witness.1 run.2 witness.2
  · intro u part run
    exact run.length_le witness.1 witness.2

private theorem disclosure_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.disclosure := by
  intro a b s t u v x y e1 e2 shared left right
  obtain ⟨main, peer⟩ := public_ids shared
  refine ⟨public_trace callee e1 e2 shared left right, left.2.trans (shared.2.2.1.trans right.2.symm), ?_⟩
  have rl := result_contract callee _ _ _ _ e1 left
  have rr := result_contract callee _ _ _ _ e2 right
  rw [rl, rr, main, peer]

private theorem concurrency_contract (callee : Discv5.LogDistance.X86_64.EqualStatement) : requirements.concurrency := by
  constructor
  · intro a s t trace writes entry run parallel e member
    obtain ⟨fetch, load, store⟩ := (memory_contract callee a s t trace entry run).1 e member
    have reads (addr : Address) (width : Nat) (observed : e.read = some (addr, width)) (j : Nat) (hj : j < width) :
        addr + BitVec.ofNat 64 j ∉ writes := by
      intro changed
      apply parallel _ changed
      obtain ⟨_, r, available, span⟩ := load addr width observed
      have h := (span j hj).1
      rcases available with rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
    have stores (addr : Address) (width : Nat) (observed : e.write = some (addr, width)) (j : Nat) (hj : j < width) :
        addr + BitVec.ofNat 64 j ∉ writes := by
      intro changed
      exact parallel _ changed (.inr (.inr (.inr (.inr (.inl ((store addr width observed).2 j hj).1)))))
    rcases fetch with ⟨site, found, atPC, span⟩ | ⟨site, found, atPC, span⟩
    · exact ⟨site.2.len, fun j hj diff => parallel _ diff (.inl ((span j hj).1)),
        reads, stores, .inl ⟨site, found, rfl, atPC⟩⟩
    · exact ⟨site.2.len, fun j hj diff => parallel _ diff (.inr (.inl ((span j hj).1))),
        reads, stores, .inr ⟨site, found, rfl, atPC⟩⟩
  · intro a s t trace other entry run stable peerEntry
    obtain ⟨final, observed, otherRun, _, _, _⟩ := termination_contract callee a {s with mem := other} peerEntry
    have shared := disclosure_contract callee _ _ _ _ _ _ _ _ entry peerEntry (peer_public entry stable) run otherRun
    refine ⟨final, shared.1.symm ▸ otherRun, shared.2.2.symm, ?_⟩
    exact (memory_contract callee _ _ _ _ peerEntry otherRun).2

theorem verified (callee : Discv5.LogDistance.X86_64.EqualStatement) : EqualStatement := by
  refine ⟨result_contract callee, abi_contract callee, memory_contract callee, termination_contract callee,
    concurrency_contract callee, ?_, disclosure_contract callee, ?_, ?_⟩
  · intro a b s t u v x y e1 e2 shared left right
    exact public_trace callee e1 e2 shared left right
  · intro cost a b s t u v x y e1 e2 shared left right
    rw [public_trace callee e1 e2 shared left right]
  · refine ⟨?_, callee.effects⟩
    intro i member
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

end Discv5.Bucket.X86_64
