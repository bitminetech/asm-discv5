import Requirements.Discv5RequestMessageRISCV64
import Proofs.Discv5RequestMessageRISCV64Peer
import Equal.Discv5StoreBERISCV64
import Equal.Discv5RLPUIntRISCV64
import Equal.Discv5MsgFinishRISCV64

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

private theorem outputAndABI {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (run : Completed base s t trace) :
    outputAgrees p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Frame p s t :=
  fetched_reference entry RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal RISCV64.discv5_msg_finish.equal run

private theorem safe_run : requirements.memorySafety := by
  intro p s base t trace entry run
  obtain ⟨target, events, _, native, stop, _, _, _, frame, _, _, observed⟩ :=
    bounded_ethlib_run entry RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal RISCV64.discv5_msg_finish.equal
  obtain ⟨rfl, rfl⟩ := run.1.end_unique entry run.2 native stop
  exact ⟨serialization_granted entry RISCV64.discv5_msg_finish.equal observed, frame⟩

private theorem public_trace : requirements.publicTrace := by
  intro p base a b af bf left right ea eb same ra rb
  exact ⟨fetched_public_trace ea eb RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal
    RISCV64.discv5_msg_finish.equal same ra rb, ra.2.trans ((congrArg some same.continuation).trans rb.2.symm)⟩

private theorem peer_runs : requirements.concurrency := by
  constructor
  · intro p s base t trace writes entry run peer
    have ⟨granted, frame⟩ := safe_run p s base t trace entry run
    refine ⟨trace_peer_disjoint granted peer, ?_⟩
    intro w seen
    apply frame.outside
    rintro ⟨a, ⟨r, member, hit⟩, alias⟩
    exact (peer w seen).2 a ⟨r, List.mem_append_right _ member, hit⟩ alias.symm
  · intro p s base t trace writes entry run peer updatedEntry
    obtain ⟨same, id⟩ := peer_inputs entry peer
    obtain ⟨u, events, next, _, _, _⟩ :=
      fetched_terminates updatedEntry RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal RISCV64.discv5_msg_finish.equal
    have equal := (public_trace p base s _ t u trace events entry updatedEntry same run next).1
    subst events
    have ⟨bytes, encoded, agree⟩ :=
      output_disclosure entry updatedEntry RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal
        RISCV64.discv5_msg_finish.equal same id run next
    have dst : destination s = destination (applyWrites s writes) :=
      congrArg (fun a => a + BitVec.ofNat 64 MsgFinish.messageOffset) same.scratch
    refine ⟨u, next, ?_, (safe_run p _ base u trace updatedEntry next).2⟩
    intro bytes actual
    have sameBytes := Except.ok.inj (actual.symm.trans encoded)
    subst bytes
    rwa [← dst] at agree

theorem _root_.RISCV64.discv5_request_message.equal : Equal requirements where
  reference := fun _ _ _ _ _ entry run => (outputAndABI entry run).1
  abi := fun _ _ _ _ _ entry run =>
    ⟨run.2, (outputAndABI entry run).2.1, (outputAndABI entry run).2.2.1, (outputAndABI entry run).2.2.2.stable.1⟩
  memorySafety := safe_run
  termination := fun _ _ _ entry => fetched_terminates entry RISCV64.discv5_store_be.equal
    RISCV64.discv5_rlp_uint.equal RISCV64.discv5_msg_finish.equal
  concurrency := peer_runs
  publicTrace := public_trace
  disclosure := fun _ _ _ _ _ _ _ _ ea eb same id ra rb =>
    output_disclosure ea eb RISCV64.discv5_store_be.equal RISCV64.discv5_rlp_uint.equal
      RISCV64.discv5_msg_finish.equal same id ra rb
  timing := by
    intro cost p base a b af bf left right ea eb same ra rb
    rw [(public_trace p base a b af bf left right ea eb same ra rb).1]
  effects := by
    intro p s base t trace entry native
    obtain ⟨grants, frame⟩ := safe_run p s base t trace entry native
    obtain ⟨effect, tags, cycle, choice, code⟩ := effects_frame entry frame
    exact ⟨effect, tags, cycle, choice, code, fun e seen => (grants e seen).1⟩

end Discv5.RequestMessage.RISCV64
