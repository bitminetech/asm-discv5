import Proofs.Discv5MsgFinishX86_64Public
import Equal.Discv5CopyX86_64
import Equal.Discv5RLPHeaderX86_64

namespace X86_64.discv5_msg_finish

open X86 Discv5.Baseline Discv5.MsgFinish.X86_64

theorem equal : Equal requirements where
  reference := by
    intro g s t trace entry completed
    exact reference_result entry
      (execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed).memory
  abi := by
    intro g s t trace entry completed
    exact (execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed).abi
  memorySafety := by
    intro g s t trace entry completed
    have native := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed
    exact ⟨native.allowed, native.frame⟩
  termination := by
    intro g s entry
    obtain ⟨t, trace, native⟩ := execute X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry
    exact ⟨t, trace, native.completed, native.bounded,
      fun _ _ done => Replay.first_unique done.1 native.completed.1 done.2.1 native.completed.2.1,
      fun _ _ run => Replay.prefix_bound run native.completed.1 native.completed.2.1⟩
  concurrency := by
    constructor
    · intro g s t trace changes entry completed peer e listed w present
      have native := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed
      have grant := native.allowed e listed
      refine ⟨?_, ?_, ?_⟩
      · intro j hj same
        exact peer w present (.inl (same ▸ (grant.2.1 j hj).1))
      · intro a n read i hi same
        rcases (grant.2.2.1 a n read i hi).1 with source | stack | link
        · exact peer w present (.inr (.inl (same ▸ source)))
        · exact peer w present (.inr (.inr (.inr (.inl (same ▸ stack)))))
        · exact peer w present (.inr (.inr (.inr (.inr (same ▸ link)))))
      · intro a n write i hi same
        rcases (grant.2.2.2 a n write i hi).1 with dest | stack
        · exact peer w present (.inr (.inr (.inl (same ▸ dest))))
        · exact peer w present (.inr (.inr (.inr (.inl (same ▸ stack)))))
    · intro g s t trace changes entry completed peer peerEntry
      obtain ⟨pin, kindSame, payloadSame⟩ := peer_input entry peer
      have native := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed
      obtain ⟨u, events, after⟩ := execute X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal peerEntry
      have exactTrace := public_trace X86_64.discv5_rlp_header.equal pin native after
      obtain ⟨dst, size, bytes⟩ := output_public pin kindSame payloadSame
      refine ⟨u, exactTrace.symm ▸ after.completed, ?_, after.frame⟩
      rw [dst, size, reference_result peerEntry after.memory, ← bytes, ← size, ← dst]
      exact (reference_result entry native.memory).symm
  publicTrace := by
    intro g h a b af bf x y ae be pin ac bc
    have left := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal ae ac
    have right := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal be bc
    exact ⟨public_trace X86_64.discv5_rlp_header.equal pin left right, ac.2.1.trans (pin.link.trans bc.2.1.symm)⟩
  disclosure := by
    intro g h a b af bf x y ae be pin kindSame payloadSame ac bc
    have left := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal ae ac
    have right := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal be bc
    exact (reference_result ae left.memory).trans ((output_public pin kindSame payloadSame).2.2.trans
      (reference_result be right.memory).symm)
  timing := by
    intro latency g h a b af bf x y ae be pin ac bc
    have left := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal ae ac
    have right := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal be bc
    exact congrArg (cost latency) (public_trace X86_64.discv5_rlp_header.equal pin left right)
  effects := by
    intro g s t trace entry completed
    have native := execution_of_completed X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry completed
    refine ⟨native.abi.2.1, ?_⟩
    intro e listed
    have permit := native.allowed e listed
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (permit.2.1 0 permit.1).1

end X86_64.discv5_msg_finish
