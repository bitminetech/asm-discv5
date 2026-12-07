import Proofs.Discv5RequestMessageX86_64Peer
import Equal.Discv5StoreBEX86_64
import Equal.Discv5RLPUIntX86_64
import Equal.Discv5MsgFinishX86_64
import Equal.Discv5RLPHeaderX86_64
import Equal.Discv5CopyX86_64

namespace X86_64.discv5_request_message

open X86 Discv5.Baseline Discv5.RequestMessage.X86_64

private theorem execute_checked {g : Authority} {s : Cpu} (entry : Entry g s) :
    ∃ t trace, Execution g s t trace :=
  execute X86_64.discv5_store_be.equal X86_64.discv5_rlp_uint.equal X86_64.discv5_msg_finish.equal
    X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry

private theorem checked {g : Authority} {s t : Cpu} {trace : List Access} (entry : Entry g s)
    (result : completed s t trace) : Execution g s t trace :=
  execution_of_completed X86_64.discv5_store_be.equal X86_64.discv5_rlp_uint.equal X86_64.discv5_msg_finish.equal
    X86_64.discv5_rlp_header.equal X86_64.discv5_copy.equal entry result

theorem equal : Discv5.Baseline.Equal requirements where
  reference _ _ _ _ entry returned := (checked entry returned).result
  abi _ _ _ _ entry returned := by
    have actual := checked entry returned
    exact ⟨actual.stack, actual.context, actual.kept⟩
  memorySafety _ _ _ _ entry returned := by
    have actual := checked entry returned
    exact ⟨actual.allowed, actual.frame⟩
  termination _ _ entry := by
    obtain ⟨t, trace, run⟩ := execute_checked entry
    refine ⟨t, trace, run.retires, run.bound, ?_, ?_⟩
    · intro u events endAt
      exact endAt.1.first_unique run.retires.1 endAt.2.1 run.retires.2.1
    · intro u events prefixRun
      exact prefixRun.prefix_bound run.retires.1 run.retires.2.1
  concurrency := by
    constructor
    · intro g s t trace writes entry done peer
      exact trace_disjoint (checked entry done).allowed peer
    · intro g s t trace writes entry done peer after
      obtain ⟨agree, identifier⟩ := peer_input entry peer
      obtain ⟨u, events, run⟩ := execute_checked after
      have actual := checked entry done
      have same := run.exactTrace.trans ((trace_public agree).symm.trans actual.exactTrace.symm)
      refine ⟨u, same ▸ run.retires, ?_, run.frame⟩
      intro bytes expected
      obtain ⟨oldBytes, oldRef, old⟩ := actual.result
      obtain ⟨newBytes, newRef, new⟩ := run.result
      change resultBytes s = .ok oldBytes at oldRef
      change resultBytes {s with mem := applyWrites s.mem writes} = .ok newBytes at newRef
      rw [← bytes_public agree identifier, expected] at newRef
      rw [expected] at oldRef
      have oldEq := Except.ok.inj oldRef
      have newEq := Except.ok.inj newRef
      subst oldBytes
      subst newBytes
      exact new.trans old.symm
  publicTrace _ _ _ _ _ _ _ _ left right pub first second := by
    have ar := checked left first
    have br := checked right second
    exact ⟨ar.exactTrace.trans ((trace_public pub).trans br.exactTrace.symm),
      first.2.1.trans (pub.link.trans second.2.1.symm)⟩
  disclosure _ _ a b _ _ _ _ left right pub id first second := by
    obtain ⟨bytes, leftRef, outLeft⟩ := (checked left first).result
    obtain ⟨other, rightRef, outRight⟩ := (checked right second).result
    change resultBytes a = .ok bytes at leftRef
    change resultBytes b = .ok other at rightRef
    have sameBytes := leftRef.symm.trans ((bytes_public pub id).trans rightRef)
    cases Except.ok.inj sameBytes
    exact ⟨bytes, leftRef, rightRef, outLeft.trans outRight.symm⟩
  timing latency _ _ _ _ _ _ _ _ left right pub first second := by
    have ar := checked left first
    have br := checked right second
    exact congrArg (cost latency) (ar.exactTrace.trans ((trace_public pub).trans br.exactTrace.symm))
  effects _ _ _ trace entry done := by
    have actual := checked entry done
    refine ⟨actual.context, ?_⟩
    intro e found
    have grant := actual.allowed e found
    have code := (grant.2.1 0 grant.1).1
    simpa only [BitVec.add_zero] using code

end X86_64.discv5_request_message
