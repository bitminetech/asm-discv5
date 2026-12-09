import Requirements.Discv5EmitFoundX86_64Contract
import Proofs.Discv5EmitFoundX86_64Native

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

structure CanonicalFacts (s t : Cpu) (trace : Transcript) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 1000
  result : ∀ enr, Cache s enr → Result s t enr
  live : t.ms = none
  returned : t.rip = continuation s
  stack : t.regs.rsp = s.regs.rsp + 8#64
  registers : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  effects : ReturnedEffects s t
  outside : ∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.read a = s.mem.read a

theorem run (action : CheckedAction) (copy : CheckedCopy) {g : Grants} {actual : Nat} {s : Cpu}
    (entry : Entry g actual s) : ∃ t trace, CanonicalFacts s t trace := by
  by_cases fits : Fits s
  · obtain ⟨t, trace, completed, bound, result, live, returned, stack, regs, _, effects, outside⟩ :=
      run_emitted_reference action copy entry fits
    exact ⟨t, trace, ⟨completed, bound, result, live, returned, stack, regs, effects, outside⟩⟩
  · obtain ⟨t, trace, completed, bound, result, live, returned, stack, regs, effects, outside⟩ :=
      run_rejected action entry fits
    exact ⟨t, trace, ⟨completed, by omega, result, live, returned, stack, regs, effects,
      fun a st _ _ => outside a st⟩⟩

theorem complete_contract (action : CheckedAction) (copy : CheckedCopy) {g : Grants}
    {actual : Nat} {s t : Cpu} {trace : Transcript} (entry : Entry g actual s) (executed : Completed s t trace) :
    CanonicalFacts s t trace := by
  obtain ⟨v, canonical, facts⟩ := run action copy entry
  obtain ⟨rfl, rfl⟩ := completed_unique action entry executed facts.completed
  exact facts

private theorem outside_peer {s u : Cpu} (pub : SamePublic s u) (a : Address)
    (frame : ¬ LocalWrite s a) (bytes : ¬(actionBytes s).Contains a) (count : ¬(usedWord s).Contains a) :
    ¬ LocalWrite u a ∧ ¬(actionBytes u).Contains a ∧ ¬(usedWord u).Contains a := by
  have output := output_public pub
  obtain ⟨_, sp, _, _, _, len, _, buffer, _, _⟩ := pub
  constructor
  · simpa only [LocalWrite, stack, actionStack, sp] using frame
  constructor
  · show ¬ (Region.mk (actionBytes u).base (length (cachedLength u))).Contains a
    rw [← output, ← len]
    exact bytes
  · simpa only [usedWord, Discv5.Action.X86_64.countField, buffer] using count

theorem prove (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := fun _ _ _ _ _ enr entry cache executed => (complete_contract action copy entry executed).result enr cache
  abi := by
    intro g actual s t trace entry executed
    have facts := complete_contract action copy entry executed
    exact ⟨facts.live, facts.returned, facts.stack, facts.registers⟩
  memorySafety := memory_grants action copy
  termination := by
    intro g actual s entry
    obtain ⟨t, trace, facts⟩ := run action copy entry
    have native := completed_native entry facts.completed
    refine ⟨t, trace, facts.completed, facts.bound, native,
      (fun _ _ other => completed_unique action entry other facts.completed), ?_⟩
    intro u n candidate
    exact ⟨native.extension candidate facts.returned, fun short => native.progress candidate facts.returned short⟩
  concurrency := by
    intro g actual s u t trace enr left right pub _ cache executed
    obtain ⟨v, other, facts⟩ := run action copy right
    have same := public_trace action copy g actual s u t v trace other left right pub executed facts.completed
    exact ⟨v, same.symm ▸ facts.completed, facts.result enr cache⟩
  publicTrace := public_trace action copy
  disclosure := by
    intro g actual s u t v trace other left right pub executed ran
    have eq := public_trace action copy g actual s u t v trace other left right pub executed ran
    have result := (complete_contract action copy left executed).outside
    have result' := (complete_contract action copy right ran).outside
    refine ⟨eq, ?_⟩
    intro a frame bytes count
    obtain ⟨frame', bytes', count'⟩ := outside_peer pub a frame bytes count
    exact ⟨result a frame bytes count, result' a frame' bytes' count'⟩
  timing := by
    intro body actionCost copyCost g actual s u t v trace other left right pub executed ran
    exact congrArg (publicCost body actionCost copyCost)
      (public_trace action copy g actual s u t v trace other left right pub executed ran)
  effects := fun _ _ _ _ _ entry executed => (complete_contract action copy entry executed).effects

end Discv5.EmitFound.X86_64
