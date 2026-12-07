import Proofs.Discv5ShellClockRISCV64LinuxPrologue
import Proofs.Discv5ShellClockRISCV64LinuxReturn
import Proofs.Discv5ShellClockRISCV64LinuxOutput

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

def programTrace (s : Machine) (clock : ClockCompletion) (random : RandomReply) : List Observation :=
  prologueTrace s ++
    [publicEvent (pc s) (sp s) (destination s) nestedSlot] ++
    (Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc s)) (frame (sp s)).base clock).map Observation.nested ++
    bodyTrace (pc s) (sp s) (destination s) (Discv5.ShellNow.reference clock.reply) random ++ epilogueTrace s

theorem run_composed (callee : Equal Discv5.ShellNow.LinuxRISCV64.requirements)
    {p : Placement} {s : Machine} (e : Entry p s)
    (clock : ClockCompletion) (random : RandomReply) :
    ∃ t trace, Finished p clock random s t trace ∧ trace.length ≤ 49 ∧ trace = programTrace s clock random ∧
      Kept s t ∧ Restored s t ∧ FramePreserved p s s t ∧
      (∀ event ∈ Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc s)) (frame (sp s)).base clock,
        Granted p s (.nested event)) ∧
      (∀ value, reference clock.reply random = .ok value → outputRead p t (destination s) value) ∧
      t.regs.get? .x10 = some (resultStatus (Discv5.ShellNow.reference clock.reply) random) := by
  obtain ⟨atCall, rf, original, before, initialRegs, cursor, stack, output, failure, saved, frameSame, exactPrologue, prologue⟩ :=
    run_prologue e clock random
  obtain ⟨afterCall, ⟨child⟩⟩ :=
    invoke_nested callee e cursor stack (prepare_nested_registers cursor) clock random
  have savedChild : Saved p s afterCall original 7 := by
    apply saved_stable e saved
    intro v inside
    apply child.memory
    rintro ⟨w, nested, alias⟩
    change (nestedFrame (sp s)).Contains w at nested
    change p.backing w = p.backing v at alias
    apply e.boundary.dataDistinct w v (Or.inr (Or.inl nested)) (Or.inl inside) _ alias
    intro eq
    subst w
    exact e.stackSeparate v inside nested
  have preservedOutput : afterCall.regs.get? .x9 = some (destination s) := by
    rw [child.saved.registers .x9 rfl]
    unfold linkedState
    rw [read_put_other _ .PC .x9 _ (by decide), read_put_other _ .x1 .x9 _ (by decide),
      read_put_other _ .nextPC .x9 _ (by decide), read_put_other _ .nextPC .x9 _ (by decide)]
    exact output ▸ cursor.known .s1
  have preservedFailure : afterCall.regs.get? .x18 = some 8#64 := by
    rw [child.saved.registers .x18 rfl]
    unfold linkedState
    rw [read_put_other _ .PC .x18 _ (by decide), read_put_other _ .x1 .x18 _ (by decide),
      read_put_other _ .nextPC .x18 _ (by decide), read_put_other _ .nextPC .x18 _ (by decide)]
    exact failure ▸ cursor.known .s2
  obtain ⟨epilogueStart, middle, live, here, status, esp, mem, exactBody, body⟩ :=
    run_body e clock random child.stable child.resume child.time preservedOutput preservedFailure child.stack
  have savedBody : Saved p s epilogueStart original 7 := by
    apply saved_stable e savedChild
    intro v inside
    have separated : ∀ u, (tick (destination s)).Contains u → p.backing u ≠ p.backing v := by
      intro u hu
      apply e.boundary.dataDistinct u v (Or.inr (Or.inr hu)) (Or.inl inside)
      intro eq
      subst u
      exact e.tickSeparate.1 v hu inside
    rw [mem]
    unfold bodyMemory
    split
    · rfl
    · have entropyFrame := completeRandom_frame (s := Discv5.ENREndpoint.RISCV64.writeRAM afterCall
          (p.backing (destination s)) 8 (Discv5.ShellNow.reference clock.reply))
          e random 0 (p.backing v) separated
      exact entropyFrame.trans (writeOutside e (destination s) (Or.inr (firstTickWord e))
        e.outputAlignment _ _ (fun i hi => separated _ (firstTickWord e i hi)))
  obtain ⟨finished, suffix, pcOut, result, kept, restored, finalMem, exactReturn, returnReplay⟩ :=
    run_return e clock random original initialRegs live here esp _ status savedBody
  refine ⟨finished, _, ⟨prologue.append (child.replay.append (body.append returnReplay)), pcOut⟩,
    ?_, ?_, kept, restored, ?_, ?_, ?_, result⟩
  · have bounded : before.length = 10 := by rw [exactPrologue]; rfl
    have finishBound : suffix.length = 10 := by rw [exactReturn]; rfl
    have bodyBound : middle.length ≤ 10 := by
      rw [exactBody]
      unfold bodyTrace
      split
      · change 1 ≤ 10
        decide
      · split <;> first | (change 9 ≤ 10; decide) | (change 10 ≤ 10; decide)
    simp only [List.length_append, List.length_cons, List.length_map, bounded, finishBound]
    have := child.traceBound
    omega
  · rw [exactPrologue, exactBody, exactReturn, child.traceExact]
    simp only [programTrace, List.cons_append, List.append_assoc]
    rfl
  · intro a outside
    have calleeSame := child.memory a (by
      rintro ⟨w, hw, same⟩
      exact outside ⟨w, Or.inr (Or.inl hw), same⟩)
    have bodySame : epilogueStart.mem[a.toNat]? = afterCall.mem[a.toNat]? := by
      rw [mem]
      unfold bodyMemory
      split
      · rfl
      · have entropySame := completeRandom_frame (s := Discv5.ENREndpoint.RISCV64.writeRAM afterCall
          (p.backing (destination s)) 8 (Discv5.ShellNow.reference clock.reply)) e random 0 a
            (fun v inside alias => outside ⟨v, Or.inr (Or.inr inside), alias⟩)
        exact entropySame.trans (writeOutside e (destination s) (Or.inr (firstTickWord e))
          e.outputAlignment _ _ (fun i fit alias => outside ⟨_, Or.inr (Or.inr (firstTickWord e i fit)), alias⟩))
    rw [finalMem, bodySame, calleeSame, frameSame a outside]
  · rw [← child.traceExact]
    exact child.grants
  · intro value spec
    unfold reference at spec
    dsimp only at spec
    split at spec
    · contradiction
    · rename_i usable
      split at spec
      · cases spec
        exact output_after_body e _ _ usable (finalMem.trans mem)
      · contradiction

end Discv5.ShellClock.RISCV64.Linux
