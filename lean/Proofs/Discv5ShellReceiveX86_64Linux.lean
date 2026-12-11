import Requirements.Discv5ShellReceiveX86_64Linux

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

private theorem WaitPlan.Effects.sameReceipts {socket deadline first primary}
    {plan : WaitPlan socket deadline first primary} {a b : List Effect}
    (firstShape : plan.Effects a) (secondShape : plan.Effects b) :
    a.map Effect.receipt = b.map Effect.receipt := by
  cases firstShape <;> cases secondShape <;> simp_all [Effect.receipt]

private theorem TailPlan.Effects.sameReceipts {socket result}
    {plan : TailPlan socket result} {a b : List Effect}
    (firstShape : plan.Effects a) (secondShape : plan.Effects b) :
    a.map Effect.receipt = b.map Effect.receipt := by
  cases firstShape <;> cases secondShape <;> rfl

private theorem Exchange.Effects.sameReceipts {socket deadline}
    {native : Exchange socket deadline} {a b : List Effect}
    (firstShape : native.Effects a) (secondShape : native.Effects b) :
    a.map Effect.receipt = b.map Effect.receipt := by
  obtain ⟨wait, tail, aWait, aTail, rfl⟩ := firstShape
  obtain ⟨nextWait, nextTail, bWait, bTail, rfl⟩ := secondShape
  simp only [List.map_append, aWait.sameReceipts bWait, aTail.sameReceipts bTail]

private theorem certified {g table socket deadline s t trace effects}
    (e : Entry g table socket deadline s) {native : Exchange socket deadline}
    (valid : native.Accepts effects) (done : Finished s t trace effects) :
    ReturnState s t native.result.event ∧ TraceWithin s trace ∧ native.Effects effects ∧
      trace.length ≤ 171 ∧ effects.length ≤ 5 := by
  obtain ⟨v, observed, actual, complete, state, shape, count, bound, inside⟩ := completed_delivery e native
  obtain ⟨specified, expected, receipts⟩ := valid
  obtain ⟨rfl, rfl, rfl⟩ := complete.1.unique_receipts done.1
    ((shape.sameReceipts expected).trans receipts) complete.2 done.2
  exact ⟨state, inside, shape, bound, count⟩

private theorem output_hidden (s : Cpu) : HidesOutput (outputHidden s) s :=
  fun _ inside => decide_eq_true inside

private theorem output_visible {g table socket deadline s} (e : Entry g table socket deadline s) :
    Visible (outputHidden s) s := by
  intro a accessible
  apply decide_eq_false
  intro hidden
  have written : Writes s a := .inr hidden
  rcases accessible with code | (stack | ret | ctx | deadlineInput)
  · exact e.codeApart a code written
  · exact e.outputApart a stack hidden
  · exact e.inputApart _ (by simp) a ret written
  · exact e.inputApart _ (by simp) a ctx written
  · exact e.inputApart _ (by simp) a deadlineInput written

private theorem same_public {g table socket deadline s u t v trace other effects alternate}
    (e : Entry g table socket deadline s) {native : Exchange socket deadline}
    (valid : native.Accepts effects) (pair : Paired s u t v trace other effects alternate) :
    trace = other ∧ erase (outputHidden s) t = erase (outputHidden s) v := by
  obtain ⟨pub, receipts, first, second⟩ := pair
  have regs := erase_eq_nonmemory pub
  have liveLink : continuation u = continuation s := by
    change u.mem.readSize .q u.regs.rsp = s.mem.readSize .q s.regs.rsp
    have stack  := congrArg (fun x : Cpu => x.regs.rsp) regs
    change u.regs.rsp = s.regs.rsp at stack
    rw [stack]
    apply eraseMemory_readN _ _ _ (congrArg Cpu.mem pub.symm)
    intro i fit
    apply output_visible e _ (.inr (.inr (.inl ?_)))
    exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit
  have base  := congrArg Cpu.rip regs
  have stack  := congrArg (fun x : Cpu => x.regs.rsp) regs
  change u.regs.rsp = s.regs.rsp at stack
  obtain ⟨out, run, eq⟩ := first.1.erase_run e (output_visible e) (output_hidden s)
    (certified e valid first).2.1 pub.symm receipts
  have atOut : out.rip = continuation s := (congrArg Cpu.rip eq).trans first.2
  have atOther : v.rip = continuation s := second.2.trans liveLink
  have again := second.1
  rw [base, liveLink, stack] at again
  obtain ⟨rfl, h⟩ := run.unique again atOut atOther
  exact ⟨h, eq.symm⟩

theorem equal : Equal requirements where
  reference := by
    intro g table socket deadline s t trace effects native e valid done
    have state := (certified e valid done).1
    exact ⟨state.2.1, state.2.2.2.2.1, native.zeroIdleReached⟩
  abi := by
    intro g table socket deadline s t trace effects native e valid done
    obtain ⟨rsp, _, running, _, _, df, registers⟩ := (certified e valid done).1
    exact ⟨running, done.2, rsp, df.trans e.direction.symm, done.1.ambient, registers⟩
  memorySafety := by
    intro g table socket deadline s t trace effects native e valid done
    have state := certified e valid done
    exact ⟨state.2.1, state.1.2.2.2.1, e.codeGrant, e.readGrant, e.writeGrant⟩
  termination := by
    constructor
    · intro g table socket deadline s native e
      obtain ⟨t, trace, effects, done, _, shape, _, bound, _⟩ := completed_delivery e native
      obtain ⟨v, before, specified, complete, expected, prefixes⟩ := completed_prefix_bound e native
      obtain ⟨rfl, rfl, rfl⟩ := complete.1.unique_receipts done.1
        (expected.sameReceipts shape) complete.2 done.2
      refine ⟨_, _, _, done, shape, bound, ?_, prefixes⟩
      intro u other actual valid again
      obtain ⟨specified, expected, receipts⟩ := valid
      exact again.1.unique_receipts done.1 (receipts.symm.trans (expected.sameReceipts shape)) again.2 done.2
    · constructor
      · intro g table socket deadline s clock e _
        obtain ⟨p, trace, effects, run, pending, rfl, inside, bound, timeout⟩ := pending_initial e clock
        exact ⟨p, trace, run, pending, inside, bound, timeout⟩
      · intro g table socket deadline s first primary e finite positive expired second receipt ahead
        exact pending_after_saturated e first primary finite positive expired second receipt ahead
  concurrency := by
    refine ⟨?_, ?_, ?_⟩
    · intro g table socket deadline s t trace effects native e valid done a byte peer _ _
      have unchanged := peer_return e peer byte
      refine ⟨?_, done.2.trans unchanged.symm⟩
      rw [unchanged]
      exact done.1.commute e peer byte (certified e valid done).2.1
    · intro g table socket deadline s native e
      obtain ⟨t, trace, effects, done, shape, prefixes⟩ := completed_prefix_bound e native
      exact ⟨t, trace, effects, done, shape, fun _ _ _ _ pre split a byte peer _ _ =>
        pre.commute e peer byte (prefixes _ _ _ _ pre split).2⟩
    · intro g table socket deadline s fd identity e away
      exact { e with owns := by simpa [Owns, Ne.symm away] using e.owns }
  publicTrace := by
    intro g table socket deadline s u t v trace other effects alternate native e accepted pair
    exact (same_public e accepted pair).1
  disclosure := by
    intro g table socket deadline s u t v trace other effects alternate native e accepted pair
    exact (same_public e accepted pair).2
  timing := by
    intro cost g table socket deadline s u t v trace other effects alternate native e accepted pair
    rw [(same_public e accepted pair).1]
  effects := by
    intro g table socket deadline s t trace effects native e valid done
    have state := certified e valid done
    exact ⟨e.owns, state.2.2.1, state.2.2.2.2⟩

end Discv5.ShellReceive.X86_64.Linux
