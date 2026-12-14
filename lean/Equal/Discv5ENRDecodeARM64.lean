import Requirements.Discv5ENRDecodeARM64

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Discv5.Hash.ARM64 (ScheduledPath)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

variable {d : DecoderLayout}

private theorem scheduledPrefix {prog : Program} {env : Environment d} {tick start trace last}
    (full : ScheduledPath prog env tick start trace last) (link : BitVec 64)
    (returned : last.pc = link) (first : ∀ e ∈ trace, e.pc ≠ link)
    {events other} (prefixRun : ScheduledPath prog env tick start events other)
    (before : ∀ e ∈ events, e.pc ≠ link) :
    events.length ≤ trace.length ∧ (other.pc = link → events = trace ∧ other = last) := by
  induction full generalizing events other with
  | nil tick s =>
    cases prefixRun with
    | nil => exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
    | step =>
      exact False.elim (before _ List.mem_cons_self
        ((congrArg State.pc (env.cpu tick s)).trans returned))
  | @step tick s out ins rest live fetched global race frame perm tail ih =>
    cases prefixRun with
    | nil =>
      exact ⟨Nat.zero_le _, fun linkHere => False.elim (first _ List.mem_cons_self
        ((congrArg State.pc (env.cpu tick s)).trans linkHere))⟩
    | @step _ _ _ op _ _ second _ _ _ _ suffix =>
      have same : ins = op := Option.some.inj (fetched.symm.trans second)
      subst op
      obtain ⟨le, unique⟩ := ih returned (fun e h => first e (List.mem_cons_of_mem _ h))
        suffix (fun e h => before e (List.mem_cons_of_mem _ h))
      exact ⟨Nat.succ_le_succ le, fun hit =>
        ⟨congrArg (List.cons _) (unique hit).1, (unique hit).2⟩⟩

theorem Invocation.run (c : Invocation d) (env : Environment d) (tick : Nat) :
    ∃ last trace, c.Scheduled env tick trace last ∧ c.Publication last ∧
      ScheduledResult d.base d.target d.scratch d.out c.wire env tick c.cpu trace last := by
  obtain ⟨trace, execute⟩ := c.mapped.schedule c.parser c.auth 0#32
  obtain ⟨last, result, short⟩ := execute c.cpu rfl (fun _ _ => rfl) c.permissions env tick
  exact ⟨last, trace, ⟨result.run, result.returned.pc, result.first⟩,
    ⟨result.returned.status, result.value, result.readable, short⟩, result⟩

theorem Invocation.public (a b : Invocation d) (envA envB : Environment d) (tickA tickB : Nat)
    (same : PublicInput a b) :
    ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB := by
  obtain ⟨trace, execute⟩ := a.mapped.schedule a.parser a.auth 0#32
  obtain ⟨outA, first, _⟩ := execute a.cpu rfl (fun _ _ => rfl) a.permissions envA tickA
  obtain ⟨outB, second, _⟩ := execute b.cpu same.cpu same.visible b.permissions envB tickB
  exact ⟨outA, outB, trace, ⟨first.run, first.returned.pc, first.first⟩,
    second.run, second.returned.pc, second.first⟩

private theorem capacityStatus (capacity : Nat) (wire : ByteArray) :
    outcomeStatus (reference capacity wire) = 1 ↔ capacity < 10240 := by
  unfold reference referenceUsing
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i enough
    split <;> exact iff_of_false (by simp [outcomeStatus]) enough

theorem baseline : Discv5.Baseline.Equal requirements := by
  constructor
  · intro d c env tick
    obtain ⟨last, trace, run, published, result⟩ := c.run env tick
    refine ⟨last, trace, run, published, ?_⟩
    rw [result.returned.status]
    exact capacityStatus _ _
  · intro d c env tick
    obtain ⟨last, trace, run, _, result⟩ := c.run env tick
    exact ⟨last, trace, run, result.returned, result.platform⟩
  · intro d c env tick
    obtain ⟨last, trace, run, _, result⟩ := c.run env tick
    exact ⟨last, trace, run, result.access, result.frame, c.mapped.entry.layout.stackWidth⟩
  · intro d c env tick
    obtain ⟨last, trace, run, _, result⟩ := c.run env tick
    exact ⟨last, trace, run, result.returned.running, result.bounded, fun _ _ prefixRun =>
      scheduledPrefix (d := d) result.run _ result.returned.pc result.first prefixRun⟩
  · intro d c env tick
    obtain ⟨last, trace, run, _, result⟩ := c.run env tick
    exact ⟨last, trace, run, result.races⟩
  · intro d a b
    exact a.public b
  · intro d c env tick
    obtain ⟨last, trace, run, published, _⟩ := c.run env tick
    exact ⟨last, trace, run, published⟩
  · intro d a b envA envB tickA tickB cost same
    obtain ⟨outA, outB, trace, first, second⟩ := a.public b envA envB tickA tickB same
    exact ⟨outA, outB, trace, trace, first, second, rfl⟩
  · intro d c env tick
    obtain ⟨last, trace, run, _, result⟩ := c.run env tick
    exact ⟨last, trace, run, fun e h => (result.access e h).2.2⟩

end Discv5.ENRDecode.ARM64

theorem ARM64.discv5_enr_decode.equal :
    Discv5.Baseline.Equal Discv5.ENRDecode.ARM64.requirements :=
  Discv5.ENRDecode.ARM64.baseline
