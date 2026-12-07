import Proofs.Discv5ActionARM64Reference
import Proofs.Discv5ActionARM64Safety
import Proofs.Discv5ActionARM64Public

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline

abbrev ZeroTheorem := Equal Discv5.Zero.ARM64.requirements

theorem canonical_completed (callee : ZeroTheorem) {actual : Nat} {s t : State} {trace : Transcript}
    (entry : Entry actual s) (run : Completed s t trace) :
    ∃ body, trace = canonicalTrace s ∧ ReadyToReturn s body ∧ t = returned s body ∧
      t.mem = finalMemory s ∧ t.readReg64 .x0 = returnValue s ∧ UnmodifiedScratch s body ∧ SameAmbient s body := by
  obtain ⟨final, body, canonical, ready, state, mem, value, regs, effects⟩ := canonical_run callee entry
  obtain ⟨rfl, rfl⟩ := completed_unique callee entry (zero_entry entry) (fun _ _ => canonical_child entry) run canonical
  exact ⟨body, rfl, ready, state, mem, value, regs, effects⟩

private theorem reference_contract (callee : ZeroTheorem) : requirements.reference := by
  intro actual s t trace entry run
  obtain ⟨_, _, _, _, mem, value, _⟩ := canonical_completed callee entry run
  exact specified_result entry value mem

private theorem abi_contract (callee : ZeroTheorem) : requirements.abi := by
  intro actual s t trace entry run
  obtain ⟨body, _, ready, rfl, _, _, regs, _⟩ := canonical_completed callee entry run
  have running : (returned s body).status = .Running := (restored_properties ready 5).2.2
  exact ⟨returned_pc _ _, running, returned_stack _ _, returned_regs regs⟩

private theorem safe_canonical (callee : ZeroTheorem) {actual : Nat} {s : State} (entry : Entry actual s) :
    (∀ e ∈ (canonicalTrace s).body, BodyGranted s e) ∧ (∀ e ∈ (canonicalTrace s).child, ChildGranted s e) := by
  by_cases fit : size s ≤ available s
  · obtain ⟨mid, zero, _, _, _⟩ := zero_replay callee entry fit
    rw [canonicalTrace, if_pos fit]
    refine ⟨?_, child_grant callee entry fit zero⟩
    intro event inside
    simp only [Transcript.body, List.mem_append] at inside
    rcases inside with (early | store) | (emit | returning)
    · exact prelude_grant entry event early
    · exact reserve_grant entry event store
    · exact emit_grant entry fit event emit
    · exact return_grant entry event returning
  · rw [canonicalTrace, if_neg fit]
    refine ⟨?_, by simp [Transcript.child]⟩
    intro e inside
    rw [Transcript.body, List.mem_append] at inside
    exact inside.elim (prelude_grant entry e) (return_grant entry e)

private theorem memory_contract (callee : ZeroTheorem) : requirements.memorySafety := by
  intro actual s t trace entry run
  obtain ⟨body, rfl, ready, rfl, _, _, _⟩ := canonical_completed callee entry run
  obtain ⟨bodySafe, zeroSafe⟩ := safe_canonical callee entry
  have outside (a : Address) : (returned s body).mem.perm a = s.mem.perm a := by
    have stable : (returned s body).mem = body.mem := (restored_properties ready 5).2.1
    rw [stable]
    exact ready.frame.permissions a
  exact ⟨bodySafe, zeroSafe, outside⟩

private theorem termination_contract (callee : ZeroTheorem) : requirements.termination := by
  intro actual s entry
  obtain ⟨t, _, run, _, _, _, _, _⟩ := canonical_run callee entry
  exact ⟨t, canonicalTrace s, run, canonical_length s,
    fun _ _ other => completed_unique callee entry (zero_entry entry) (fun _ _ => canonical_child entry) other run⟩

private theorem public_contract (callee : ZeroTheorem) : requirements.publicTrace := by
  intro actual s u t v trace other entry peer visible run finished
  obtain ⟨_, same, _⟩ := canonical_completed callee entry run
  obtain ⟨_, also, _⟩ := canonical_completed callee peer finished
  exact same.trans ((canonical_public visible).trans also.symm)

private theorem disclosure_contract (callee : ZeroTheorem) : requirements.disclosure := by
  intro actual s u t v trace other entry peer visible run finished
  obtain ⟨_, _, _, _, _, left, _⟩ := canonical_completed callee entry run
  obtain ⟨_, _, _, _, _, right, _⟩ := canonical_completed callee peer finished
  exact ⟨public_contract callee actual s u t v trace other entry peer visible run finished,
    left.trans ((returned_public visible).trans right.symm)⟩

private theorem timing_contract (callee : ZeroTheorem) : requirements.timing := by
  intro body zero actual s u t v trace other entry peer visible run finished
  exact congrArg (PublicCost body zero) (public_contract callee actual s u t v trace other entry peer visible run finished)

private theorem allowed_body {a : Address} {s : State} {trace : Transcript}
    (grant : ∀ e ∈ trace.body, BodyGranted s e)
    (touch : ∃ e ∈ trace.body, (∃ i < 4, a = e.pc + BitVec.ofNat 64 i) ∨
      ∃ p w, (e.read = some (p, w) ∨ e.write = some (p, w)) ∧ ∃ i < w, a = p + BitVec.ofNat 64 i) : Protected s a := by
  obtain ⟨e, hit, detail⟩ := touch
  have accepted := grant e hit
  rcases detail with access | data
  · obtain ⟨i, within, rfl⟩ := access
    exact .inl (accepted.2.1 i within)
  · obtain ⟨p, w, edge, i, fit, rfl⟩ := data
    rcases edge with read | write
    · rcases accepted.2.2.1 p w read with scratch | buffer | frame
      · exact .inr (.inr (.inr (.inl (scratch i fit))))
      · exact .inr (.inr (.inr (.inr (buffer i fit))))
      · exact .inr (.inr (.inl (frame i fit)))
    · rcases (accepted.2.2.2 p w write).2 with buffer | frame
      · exact .inr (.inr (.inr (.inr (buffer i fit))))
      · exact .inr (.inr (.inl (frame i fit)))

private theorem allowed_child {a : Address} {s : State} {trace : Transcript}
    (grant : ∀ e ∈ trace.child, ChildGranted s e)
    (touch : ∃ e ∈ trace.child, (∃ i < 4, a = e.pc + BitVec.ofNat 64 i) ∨
      ∃ p w, e.write = some (p, w) ∧ ∃ i < w, a = p + BitVec.ofNat 64 i) : Protected s a := by
  obtain ⟨e, hit, fetch | data⟩ := touch
  · obtain ⟨i, fit, rfl⟩ := fetch
    exact .inr (.inl ((grant _ hit).2.1 i fit))
  · obtain ⟨p, w, edge, i, fit, rfl⟩ := data
    exact .inr (.inr (.inr (.inr ((grant _ hit).2.2 p w edge |>.2 i fit))))

private theorem concurrent_contract (callee : ZeroTheorem) : requirements.concurrency := by
  constructor
  · intro actual s t trace entry run a touched
    obtain ⟨read, writes, _⟩ := memory_contract callee actual s t trace entry run
    rcases touched with body | child | link
    · exact .inl (allowed_body read body)
    · exact .inl (allowed_child writes child)
    · exact .inr link
  · intro actual s u t trace entry peer visible _ _ run
    obtain ⟨v, _, finished, _, _, mem, value, _⟩ := canonical_run callee peer
    have traceEq := public_contract callee actual s u t v trace (canonicalTrace u) entry peer visible run finished
    exact ⟨v, traceEq.symm ▸ finished, specified_result peer value mem⟩

private theorem effect_contract (callee : ZeroTheorem) : requirements.effects := by
  intro actual s t trace entry run
  obtain ⟨_, _, _, rfl, _, _, _, same⟩ := canonical_completed callee entry run
  exact returned_ambient same

theorem prove (callee : ZeroTheorem) : Equal requirements :=
  ⟨reference_contract callee, abi_contract callee, memory_contract callee, termination_contract callee,
    concurrent_contract callee, public_contract callee, disclosure_contract callee, timing_contract callee,
    effect_contract callee⟩

end Discv5.Action.ARM64
