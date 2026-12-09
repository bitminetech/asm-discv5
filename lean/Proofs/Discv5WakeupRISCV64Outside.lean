import Proofs.Discv5WakeupRISCV64Outcome

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement stack patch_word_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def PrivatePhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, ((stack s).Contains a ∨ (nestedStack s).Contains a) ∧ p.physical a = phys

def PublishedPhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, ((Region.mk (Discv5.Action.RISCV64.countField p s) 8).Contains a ∨
    (Region.mk (Discv5.Action.RISCV64.output p s) 24).Contains a) ∧ p.physical a = phys

theorem pushed_outside_private {p : Placement} {s : Machine} {base phys : Address}
    (entry : FrameEntry p s base) (save : Saved) (values : SavedValues s) (current : Machine)
    (outside : ¬ PrivatePhysical p s phys) :
    (pushed p base s save values current).mem[phys.toNat]? = current.mem[phys.toNat]? := by
  obtain ⟨span, aligned⟩ := saved_span entry save
  change (Discv5.Bucket.RISCV64.patchWord (prepared base save.spill current)
    (p.physical (save.address s)) (save.value values)).mem[phys.toNat]? = _
  apply patch_word_outside
  intro i hi eq
  rw [← entry.platform.contiguous (save.address s) (fun j hj => .inl (span j hj)) aligned i hi] at eq
  exact outside ⟨_, .inl (span i hi), eq.symm⟩

theorem prepared_outside_private {p : Placement} {s : Machine} {base phys : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) (outside : ¬ PrivatePhysical p s phys) :
    (preparedState p base s values).mem[phys.toNat]? = s.mem[phys.toNat]? := by
  have same : (preparedState p base s values).mem = (prologueState p base s values).mem := advance_mem _ _ _ _ _ _
  rw [same]
  simp only [prologueState]
  rw [pushed_outside_private entry _ values _ outside, pushed_outside_private entry _ values _ outside,
    pushed_outside_private entry _ values _ outside, pushed_outside_private entry _ values _ outside]
  rfl

theorem action_stack_private {p : Placement} {s before : Machine} {phys : Address}
    (sp : Gpr.read before .sp = some (stack s).base)
    (owned : Discv5.Action.RISCV64.OwnStack p before phys) : PrivatePhysical p s phys := by
  obtain ⟨address, inside, eq⟩ := owned
  have same : stack before = nestedStack s := by
    unfold stack nestedStack Discv5.Bucket.RISCV64.stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]; rfl
  exact ⟨address, .inr (same ▸ inside), eq⟩

theorem action_published_initial {p : Placement} {s before : Machine} {base phys : Address}
    (inputs : CallInputs p s before base)
    (owned : Discv5.Action.RISCV64.Published p before phys) : PublishedPhysical p s phys := by
  obtain ⟨address, inside, eq⟩ := owned
  refine ⟨address, ?_, eq⟩
  rcases inside with count | output
  · left
    simpa only [Discv5.Action.RISCV64.countField, inputs.buffer] using count
  · right
    simpa only [Discv5.Action.RISCV64.outputRegion, Discv5.Action.RISCV64.output, inputs.buffer, inputs.used, inputs.size] using output

/-- Only the private frames and, on success, the published count/record may
change physical memory. An unsuccessful reservation changes only the frames. -/
theorem memory_frame {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) :
    (∀ phys, ¬ PrivatePhysical p s phys → ¬ PublishedPhysical p s phys →
      final.mem[phys.toNat]? = s.mem[phys.toNat]?) ∧
    (reservation p s = none → ∀ phys, ¬ PrivatePhysical p s phys → final.mem[phys.toNat]? = s.mem[phys.toNat]?) := by
  obtain ⟨values⟩ := saved_values data
  have aligned := target_even data
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  have runCompleted : Completed base s t ⟨_, actionTrace, body⟩ := .returned leading callee.pc action trailing finalPC
  obtain ⟨chosen, transcript, _, unique⟩ := completed_unique entry data values aligned
  obtain ⟨left, _⟩ := unique final trace completed
  obtain ⟨right, _⟩ := unique t _ runCompleted
  have same : final = t := left.trans right.symm
  rw [same]
  have inputs := call_inputs entry data values sp arg size ra memory
  have kindEq : Discv5.Action.RISCV64.argKind before = 6#64 := by
    unfold Discv5.Action.RISCV64.argKind
    change before.regs.get? .x11 = _ at kind
    rw [kind]; rfl
  have refEq : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) = reservation p s := by
    simp only [reservation, inputs.capacity, inputs.used, inputs.size, kindEq]
  have baseSame (phys : Address) (away : ¬ PrivatePhysical p s phys) : before.mem[phys.toNat]? = s.mem[phys.toNat]? := by
    rw [memory]
    exact prepared_outside_private entry values away
  have stackAway (phys : Address) (away : ¬ PrivatePhysical p s phys) : ¬ Discv5.Action.RISCV64.OwnStack p before phys :=
    fun h => away (action_stack_private sp h)
  unfold Discv5.Action.RISCV64.Result at actionResult
  cases referenceEq : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) with
  | none =>
    rw [referenceEq] at actionResult
    have zero : result = 0#64 := Option.some.inj (outReg.symm.trans actionResult.1)
    have all (phys : Address) (away : ¬ PrivatePhysical p s phys) : t.mem[phys.toNat]? = s.mem[phys.toNat]? := by
      rw [zeroMem zero]
      exact (actionResult.2 phys (stackAway phys away)).trans (baseSame phys away)
    exact ⟨fun phys away _ => all phys away, fun _ phys away => all phys away⟩
  | some record =>
    rw [referenceEq] at actionResult
    have output : result = Discv5.Action.RISCV64.output p before := Option.some.inj (outReg.symm.trans actionResult.1)
    have space : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before := by
      by_cases fits : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before
      · exact fits
      · have absent : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
            (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
            (Discv5.Action.RISCV64.argKind before) = none := by
          unfold Discv5.Action.reference
          change ¬ Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.capacity p before -
            Discv5.Action.bufferHeader - Discv5.Action.RISCV64.used p before at fits
          simp [fits]
        rw [referenceEq] at absent
        contradiction
    have awayAfter (phys : Address) (away : ¬ PrivatePhysical p s phys) (notPublished : ¬ PublishedPhysical p s phys) :
        after.mem[phys.toNat]? = s.mem[phys.toNat]? := by
      exact (actionResult.2.2.2 phys (stackAway phys away)
        (fun h => notPublished (action_published_initial inputs h))).trans (baseSame phys away)
    constructor
    · intro phys away notPublished
      by_cases zero : result = 0#64
      · rw [zeroMem zero]
        exact awayAfter phys away notPublished
      · rw [patchMem zero]
        have payloadAway : ∀ j < 8, phys ≠ p.physical (result + 16#64) + BitVec.ofNat 64 j := by
          intro j hj alias
          have loan := action_buffer_unchanged entry values memory data.contextValid arg data.header
          obtain ⟨owns, alignment, _⟩ := action_payload_grants entry callee loan inputs.size result outReg
            (by unfold Discv5.Action.RISCV64.Result; rw [referenceEq]; exact actionResult)
          rw [← entry.platform.contiguous (result + 16#64) (owns zero) (alignment zero) j hj] at alias
          have outputOwn : (Discv5.Action.RISCV64.outputRegion p before).Contains
              (result + 16#64 + BitVec.ofNat 64 j) := by
            rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
            have span := Discv5.Action.RISCV64.region_span (Discv5.Action.RISCV64.output_valid callee space)
              (off := 16 + j) (n := 1) (by
                change 16 + j + 1 ≤ Discv5.Action.RISCV64.size before
                rw [inputs.size]; omega)
            simpa using span 0 (by decide)
          exact notPublished (action_published_initial inputs ⟨_, .inr outputOwn, alias.symm⟩)
        rw [patch_word_outside payloadAway]
        exact awayAfter phys away notPublished
    · intro absent
      rw [← refEq, referenceEq] at absent
      contradiction

end Discv5.Wakeup.RISCV64
