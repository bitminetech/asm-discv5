import Requirements.Discv5ShellReceiveARM64Linux

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem certified {table socket deadline s t trace effects}
    (e : Entry table socket deadline s) {native : Exchange socket deadline}
    (valid : native.Accepts effects) (done : Finished s t trace effects) :
    ReturnedABI s t ∧ EventImage s t native.delivery.event ∧ Frame s t := by
  obtain ⟨trace', effects', t', replay, accepted, _, frame, abi, output⟩ := execute_exchange e native
  obtain ⟨rfl, rfl, rfl⟩ := replay.unique done (valid.trans accepted.symm)
  exact ⟨abi, output, frame⟩

private theorem return_outside_clock {table socket deadline s} (e : Entry table socket deadline s) :
    continuation s ≠ clockBase s.pc := by
  intro eq
  apply e.returnOutside (clockCode s) (by simp [executableRegions])
  rw [eq]
  have base : clockBase s.pc = (clockCode s).base + BitVec.ofNat 64 0 := by
    simp [clockCode]
  rw [base]
  exact Discv5.Bucket.ARM64.offset_in (e.regions _ (by simp [executableRegions]))
    (by change 0 < 68; decide)

private theorem return_outside_endpoint {table socket deadline s} (e : Entry table socket deadline s) :
    continuation s ≠ endpointBase s.pc := by
  intro eq
  apply e.returnOutside (endpointCode s) (by simp [executableRegions])
  rw [eq]
  have base : endpointBase s.pc = (endpointCode s).base + BitVec.ofNat 64 0 := by
    simp [endpointCode]
  rw [base]
  exact Discv5.Bucket.ARM64.offset_in (e.regions _ (by simp [executableRegions]))
    (by change 0 < 136; decide)

private theorem paired_public {table socket deadline s u t v trace other effects alternate}
    (e : Entry table socket deadline s) (pair : Paired s u t v trace other effects alternate) :
    trace = other ∧ PublicView (eventStorage s).Contains t v := by
  obtain ⟨pub, native, left, right⟩ := pair
  exact left.1.public e pub right.1 native pub left.2 right.2

theorem equal : Equal requirements where
  reference := by
    intro table socket deadline s t trace effects native e valid done
    obtain ⟨abi, output, _⟩ := certified e valid done
    exact ⟨abi.result, output, native.zeroIdleReached⟩
  abi := by
    intro table socket deadline s t trace effects native e valid done
    exact ⟨(certified e valid done).1, done.1.ambient, fun _ kept => done.1.keptReg kept⟩
  memorySafety := by
    intro table socket deadline s t trace effects native e valid done
    exact ⟨done.1.traceWithin e, (certified e valid done).2.2⟩
  termination := by
    constructor
    · intro table socket deadline s native e
      obtain ⟨trace, effects, t, done, accepted, bound, _, _, _⟩ := execute_exchange e native
      refine ⟨t, trace, effects, done, accepted, bound, ?_, ?_⟩
      · intro u other actual valid complete
        exact done.unique complete (valid.trans accepted.symm)
      · intro mid pre used rest path split
        have joined := congrArg (List.map Effect.receipt) split
        rw [List.map_append] at joined
        obtain ⟨suffix, eq⟩ := path.extend_trace done joined (return_outside_clock e) (return_outside_endpoint e)
        constructor
        · rw [eq, List.length_append] at bound
          omega
        · intro o member
          exact done.1.traceWithin e o (by rw [eq]; exact List.mem_append_left _ member)
    · constructor
      · intro table socket deadline s clock e
        obtain ⟨trace, run, bound, pending, args, _⟩ := first_wait_pending e clock
        exact ⟨_, trace, run, pending, run.traceWithin e, bound, args⟩
      · intro table socket deadline s first primary e valid positive expired second receipt ahead
        obtain ⟨p, trace, call, run, bound, pending, unarmed, saturated⟩ :=
          fallback_wait_pending e first primary valid positive expired second receipt ahead
        exact ⟨p, trace, call, run, pending, run.traceWithin e, bound, unarmed, saturated⟩
  concurrency := by
    refine ⟨?_, ?_, ?_⟩
    · intro table socket deadline s t trace effects native e valid done a byte peer writable
      exact ⟨done.1.commute e peer byte, done.2⟩
    · intro table socket deadline s native e
      obtain ⟨trace, effects, t, done, accepted, _, _, _, _⟩ := execute_exchange e native
      exact ⟨t, trace, effects, done, accepted, fun _ _ _ _ pre _ _ byte peer _ =>
        pre.commute e peer byte⟩
    · intro table socket deadline s fd identity e away
      exact { e with owns := by simpa [Owns, Ne.symm away] using e.owns }
  publicTrace := by
    intro table socket deadline s u t v trace other effects alternate native e accepted pair
    exact (paired_public e pair).1
  disclosure := by
    intro table socket deadline s u t v trace other effects alternate native e accepted pair
    exact (paired_public e pair).2
  timing := by
    intro cost table socket deadline s u t v trace other effects alternate native e accepted pair
    rw [(paired_public e pair).1]
  effects := by
    intro table socket deadline s t trace effects native e accepted done
    exact ⟨e.owns, accepted, native.receiptBound accepted⟩

end Discv5.ShellReceive.ARM64.Linux
