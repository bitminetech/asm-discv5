import Proofs.Discv5RequestMessageARM64Peer
import Equal.Discv5StoreBEARM64
import Equal.Discv5RLPUIntARM64
import Equal.Discv5MsgFinishARM64
import Equal.Discv5RLPHeaderARM64
import Equal.Discv5CopyARM64

namespace ARM64.discv5_request_message

open Arm64 Discv5.Baseline Discv5.RequestMessage.ARM64

private theorem execute_checked {s : State} (entry : Entry s) :
    ∃ t trace, Execution s t trace :=
  execute ARM64.discv5_store_be.equal ARM64.discv5_rlp_uint.equal ARM64.discv5_msg_finish.equal
    ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry

private theorem checked {s t : State} {trace : List Access} (entry : Entry s)
    (result : completed s t trace) : Execution s t trace :=
  execution_of_completed ARM64.discv5_store_be.equal ARM64.discv5_rlp_uint.equal ARM64.discv5_msg_finish.equal
    ARM64.discv5_rlp_header.equal ARM64.discv5_copy.equal entry result

theorem equal : Discv5.Baseline.Equal requirements where
  reference s t trace entry returned := (checked entry returned).result
  abi s t trace entry returned := by
    have actual := checked entry returned
    exact ⟨actual.stack, actual.ambient, actual.preserved⟩
  memorySafety s t trace entry returned := by
    have actual := checked entry returned
    exact ⟨actual.allowed, actual.frame.outside, actual.frame.perm⟩
  termination s entry := by
    obtain ⟨t, trace, run⟩ := execute_checked entry
    refine ⟨t, trace, run.retires, run.bound, run.retires.1.native, ?_, ?_⟩
    · intro u events done
      exact done.1.first_unique run.retires.1 done.2.1 run.retires.2.1
    · intro u path done
      exact first_native_unique path run.retires.1.native done run.retires.2.1
  concurrency := by
    constructor
    · intro s t trace writes entry done peer
      exact trace_disjoint (checked entry done).allowed peer
    · intro s t trace writes entry done peer after
      obtain ⟨agree, identifier⟩ := peer_input entry peer
      obtain ⟨u, events, run⟩ := execute_checked after
      have actual := checked entry done
      have same := run.observed.trans ((trace_public agree).symm.trans actual.observed.symm)
      refine ⟨u, same ▸ run.retires, ?_, run.frame.outside⟩
      intro bytes expected
      obtain ⟨oldBytes, oldRef, old⟩ := actual.result
      obtain ⟨newBytes, newRef, new⟩ := run.result
      change resultBytes s = .ok oldBytes at oldRef
      change resultBytes (s.setMem (applyWrites s.mem writes)) = .ok newBytes at newRef
      rw [← bytes_public agree identifier, expected] at newRef
      rw [expected] at oldRef
      have oldEq := Except.ok.inj oldRef
      have newEq := Except.ok.inj newRef
      subst oldBytes
      subst newBytes
      exact new.trans old.symm
  publicTrace a b af bf x y left right pub first second := by
    have ar := checked left first
    have br := checked right second
    exact ⟨ar.observed.trans ((trace_public pub).trans br.observed.symm),
      first.2.1.trans (pub.link.trans second.2.1.symm)⟩
  disclosure a b af bf x y left right pub id first second := by
    obtain ⟨bytes, leftRef, outLeft⟩ := (checked left first).result
    obtain ⟨other, rightRef, outRight⟩ := (checked right second).result
    change resultBytes a = .ok bytes at leftRef
    change resultBytes b = .ok other at rightRef
    have sameBytes := (leftRef.symm.trans ((bytes_public pub id).trans rightRef))
    cases Except.ok.inj sameBytes
    exact ⟨bytes, leftRef, rightRef, outLeft.trans outRight.symm⟩
  timing latency a b af bf x y left right pub first second := by
    have ar := checked left first
    have br := checked right second
    exact congrArg (cost latency) (ar.observed.trans ((trace_public pub).trans br.observed.symm))
  effects s t trace entry done := by
    have actual := checked entry done
    have events := congrArg State.trace actual.ambient
    have oracle := congrArg State.oracleIdx actual.ambient
    refine ⟨events, oracle, ?_⟩
    intro e found
    have code := (actual.allowed e found).2.1 0 (by decide)
    simpa only [BitVec.add_zero] using code

end ARM64.discv5_request_message
