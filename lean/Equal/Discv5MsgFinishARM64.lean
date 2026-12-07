import Proofs.Discv5MsgFinishARM64Public
import Equal.Discv5CopyARM64
import Equal.Discv5RLPHeaderARM64

namespace ARM64.discv5_msg_finish

open Arm64 Discv5.Baseline Discv5.MsgFinish.ARM64

theorem equal : Equal requirements where
  reference := by
    intro s t trace entry completed
    exact reference_result entry (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed).1
  abi := by
    intro s t trace entry completed
    have final := (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed).1.restored
    exact ⟨final.stack, final.preserved.ambient, final.registers⟩
  memorySafety := by
    intro s t trace entry completed
    obtain ⟨native, eq⟩ :=
      execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed
    refine ⟨eq.symm ▸ native.allowed, fun a out stk => native.memoryFrame.outside a stk out, ?_⟩
    funext a
    rw [native.restored.memory, memory_serialized entry, spilled,
      Discv5.Copy.ARM64.writeBytes_perm, Discv5.Copy.ARM64.writeBytes_perm]
  termination := by
    intro s entry
    obtain ⟨t, execution⟩ := execute ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry
    exact ⟨t, fullTrace s, execution.completed, trace_bound entry, execution.completed.1.native,
      fun _ _ completed => Replay.first_unique completed.1 execution.completed.1 completed.2.1 execution.completed.2.1,
      fun _ replay done => first_native_unique replay execution.completed.1.native done execution.completed.2.1⟩
  concurrency := by
    constructor
    · intro s t trace changes entry completed peer e listed w present
      obtain ⟨native, eq⟩ :=
        execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed
      have grant := native.allowed e (eq ▸ listed)
      refine ⟨?_, ?_, ?_⟩
      · intro j hj same
        exact peer w present (.inl (same ▸ grant.2.1 j hj))
      · intro a n read i hi same
        have h := (grant.2.2.1 a n read i hi).1
        rcases h with source | stack
        · exact peer w present (.inr (.inl (same ▸ source)))
        · exact peer w present (.inr (.inr (.inr (same ▸ stack))))
      · intro a n write i hi same
        have h := (grant.2.2.2 a n write i hi).1
        rcases h with dest | stack
        · exact peer w present (.inr (.inr (.inl (same ▸ dest))))
        · exact peer w present (.inr (.inr (.inr (same ▸ stack))))
    · intro s t trace changes entry completed peer peerEntry
      let other := s.setMem (applyWrites s.mem changes)
      obtain ⟨pin, kindSame, payloadSame⟩ := peer_input entry peer
      obtain ⟨native, traceEq⟩ :=
        execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed
      obtain ⟨u, after⟩ := execute ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal peerEntry
      have exactTrace := traceEq.trans (public_trace pin)
      obtain ⟨destEq, sizeEq, bytesEq⟩ := public_output pin kindSame payloadSame
      refine ⟨u, exactTrace.symm ▸ after.completed, ?_, ?_⟩
      · rw [destEq, sizeEq, reference_result peerEntry after, ← bytesEq, ← sizeEq, ← destEq]
        exact (reference_result entry native).symm
      · exact fun a out stk => after.memoryFrame.outside a stk out
  publicTrace := by
    intro a b af bf x y ae be pin ac bc
    have left :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal ae ac).2
    have right :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal be bc).2
    exact ⟨left.trans ((public_trace pin).trans right.symm), ac.2.1.trans (pin.link.trans bc.2.1.symm)⟩
  disclosure := by
    intro a b af bf x y ae be pin kindSame payloadSame ac bc
    have left :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal ae ac).1
    have right :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal be bc).1
    exact (reference_result ae left).trans ((public_output pin kindSame payloadSame).2.2.trans
      (reference_result be right).symm)
  timing := by
    intro latency a b af bf x y ae be pin ac bc
    have left :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal ae ac).2
    have right :=
      (execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal be bc).2
    exact congrArg (cost latency) (left.trans ((public_trace pin).trans right.symm))
  effects := by
    intro s t trace entry completed
    obtain ⟨native, eq⟩ :=
      execution_of_completed ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry completed
    refine ⟨(show (ambient t).trace = (ambient s).trace from
      congrArg State.trace native.restored.preserved.ambient),
      (show (ambient t).oracleIdx = (ambient s).oracleIdx from
        congrArg State.oracleIdx native.restored.preserved.ambient), ?_⟩
    intro e listed
    have grant := (native.allowed e (eq ▸ listed)).2.1 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant

end ARM64.discv5_msg_finish
