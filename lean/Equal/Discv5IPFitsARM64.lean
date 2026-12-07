import Requirements.Discv5IPFitsARM64
import Proofs.Discv5IPFitsARM64Concurrency
import Proofs.Discv5IPFitsARM64Fetch

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

private theorem caller_classes : ∀ i ∈ instructions, (timingClass i).isSome = true :=
  List.all_eq_true.mp (show instructions.all (fun i => (timingClass i).isSome) = true by decide +kernel)

private theorem lan_classes : ∀ i ∈ IPLAN.ARM64.instructions, (timingClass i).isSome = true :=
  List.all_eq_true.mp (show IPLAN.ARM64.instructions.all (fun i => (timingClass i).isSome) = true by decide +kernel)

private theorem prefix_classes :
    ∀ i ∈ Discv5.Model.PrefixEqual.ARM64.instructions, (timingClass i).isSome = true :=
  List.all_eq_true.mp (show Discv5.Model.PrefixEqual.ARM64.instructions.all
    (fun i => (timingClass i).isSome) = true by decide +kernel)

private theorem modeled {i : Instr} (found : LinkedInstruction i) : (timingClass i).isSome = true :=
  found.elim (caller_classes i) (fun h => h.elim (lan_classes i) (prefix_classes i))

private theorem completed_run {s t : State} {trace : List Access}
    (entry : Entry s) (finished : Completed s t trace) : VerifiedRun s t trace :=
  checked_return entry finished.1 finished.2

private theorem frame {s t : State} {trace : List Access}
    (entry : Entry s) (finished : Completed s t trace) : PrivateFrame s t := by
  obtain ⟨final, seen, run, unchanged, permissions⟩ := checked_run entry
  obtain ⟨rfl, _⟩ := finished.1.unique finished.2 run.replay.erase run.restored.returnPC
  exact ⟨unchanged, permissions⟩

theorem baseline : Equal requirements where
  reference := fun _ _ _ entry finished => (completed_run entry finished).result
  abi := by
    intro s t trace entry finished
    have r := (completed_run entry finished).restored
    exact ⟨r.returnPC, r.stack, r.live, r.registers, r.preserved⟩
  memorySafety := fun _ _ _ entry finished =>
    ⟨(completed_run entry finished).grants, frame entry finished⟩
  termination := by
    intro s entry
    obtain ⟨t, trace, run, _⟩ := checked_run entry
    exact ⟨t, trace, ⟨run.replay.erase, run.restored.returnPC⟩, run.limit, run.replay.native,
      fun _ _ other => other.1.unique other.2 run.replay.erase run.restored.returnPC⟩
  concurrency := by
    intro a b af bf left right ea eb separate ra rb
    exact ⟨no_concurrent_conflict separate (completed_run ea ra) (completed_run eb rb),
      frame ea ra, frame eb rb⟩
  publicTrace := fun _ _ _ _ _ _ ea eb same ra rb =>
    public_trace same (completed_run ea ra) (completed_run eb rb)
  disclosure := by
    intro a b af bf left right ea eb same ra rb
    have first := completed_run ea ra
    have second := completed_run eb rb
    exact ⟨(public_trace same first second).1, (public_result same first second).1,
      frame ea ra, frame eb rb⟩
  timing := ⟨fun _ => modeled, fun cost _ _ _ _ _ _ ea eb same ra rb =>
    congrArg (time cost) (public_trace same (completed_run ea ra) (completed_run eb rb)).1⟩
  effects := by
    intro s t trace entry complete n within
    obtain ⟨head, tail, current, next, op, headLen, split, before, after, live, inside, opcode, member,
      _, _, observed, effect⟩ := (completed_run entry complete).replay.fetch_for_event n within
    exact ⟨current, next, op, ⟨head, tail, headLen, split, before.erase, after.erase,
      live, inside, opcode, observed, effect⟩, member, modeled member⟩

end Discv5.IPFits.ARM64

theorem ARM64.discv5_ip_fits.equal : Discv5.Baseline.Equal Discv5.IPFits.ARM64.requirements :=
  Discv5.IPFits.ARM64.baseline
