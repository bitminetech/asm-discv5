import Proofs.Discv5EmitRecordRISCV64Copy
import Proofs.Discv5CopyRISCV64Presence

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option maxRecDepth 4096

def stackCells (p : Placement) (s t : Machine) : Prop :=
  ∀ a, (stack s).Contains a → t.mem[(p.physical a).toNat]? = (spillMemory p s 13).mem[(p.physical a).toNat]?

theorem stack_nested_disjoint {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (stack s).Disjoint (nestedStack s) := by
  intro a own nested
  have low := entry.stackLower
  have sp := stack_nat entry
  have bottom : ((stack s).base - 112#64).toNat = (stack s).base.toNat - 112 :=
    BitVec.toNat_sub_of_le (show 112 ≤ (stack s).base.toNat by omega)
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 112 at own
  change ((stack s).base - 112#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base - 112#64).toNat + 112 at nested
  rw [bottom] at nested
  omega

theorem stack_buffer_disjoint {p : Placement} {s : Machine} {actual : Nat} {base a b : Address}
    (entry : Entry p actual s base) (stk : (stack s).Contains a)
    (buf : (Discv5.Action.RISCV64.bufferLoan p s).Contains b) : p.physical a ≠ p.physical b := by
  intro eq
  have same := entry.platform.writeDistinct a b (.inl (.inl stk)) (.inr buf) eq
  exact (entry.stackApart a (.inl stk)).2.2 (same ▸ buf)

theorem action_stack_cells {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) : stackCells p s t := by
  intro a owns
  let phys := p.physical a
  have noStack : ¬(∃ b, (nestedStack s).Contains b ∧ p.physical b = phys) := by
    rintro ⟨b, nested, eq⟩
    have same := entry.platform.writeDistinct b a (.inl (.inr nested)) (.inl (.inl owns)) eq
    exact stack_nested_disjoint entry a owns (same ▸ nested)
  have same : (actionStart p s base).mem = (spillMemory p s 13).mem := by
    rw [actionStart, entered, put_mem, put_mem, put_mem]
    exact (prepare entry).2.memory
  have outcome := action_invocation_result entry returned
  by_cases fits : Fits p s
  · rw [if_pos fits] at outcome
    have noOutput : ¬outputPhysical p s phys := fun ⟨b, own, eq⟩ =>
      stack_buffer_disjoint entry owns (action_in_buffer entry fits own) eq.symm
    change t.mem[phys.toNat]? = _
    rw [outcome.2.2.2 phys noStack noOutput, same]
  · rw [if_neg fits] at outcome
    change t.mem[phys.toNat]? = _
    rw [outcome.2 phys noStack, same]

theorem copy_start_mem (p : Placement) (s t : Machine) (base : Address) :
    (copyStart p s t base).mem =
      (patchWord (prepared base 22 (afterBranch base t 22)) (p.physical (publishedLengthAddress p s))
        (lengthWord p s)).mem := by
  simp only [copyStart, copyArguments, entered, writeAdvance, prepared, Gpr.write, put_mem, storedLength]

theorem prepared_branch_mem (t : Machine) (base : Address) : (prepared base 22 (afterBranch base t 22)).mem = t.mem := by
  simp only [prepared, afterBranch, put_mem]

theorem copy_start_stack_cells {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s) :
    stackCells p s (copyStart p s t base) := by
  intro a owns
  obtain ⟨span, aligned⟩ := length_grant entry fits
  have contiguous := entry.platform.contiguous (publishedLengthAddress p s) (fun i hi => .inr (span i hi)) aligned
  have same := patch_word_outside (s := prepared base 22 (afterBranch base t 22))
    (physical := p.physical (publishedLengthAddress p s)) (value := lengthWord p s) (addr := p.physical a)
    (fun i hi => by rw [← contiguous i hi]; exact stack_buffer_disjoint entry owns (span i hi))
  rw [prepared_branch_mem] at same
  rw [copy_start_mem]
  exact same.trans (action_stack_cells entry returned a owns)

abbrev CheckedCopy := Equal Discv5.Copy.RISCV64.requirements

structure CopyReturned (p : Placement) (s u v : Machine) (base : Address) : Prop where
  pc : v.regs.get? .PC = some (sitePC base 27)
  sp : v.regs.get? .x2 = some (stack s).base
  frame : Frame p s v
  stack : stackCells p s v
  outsidePayload : ∀ a, ¬ (∃ v, (payloadRegion p s).Contains v ∧ p.physical v = a) →
    v.mem[a.toNat]? = u.mem[a.toNat]?
  bytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) v (cachedLength p s) (payloadRegion p s).base =
    Discv5.Copy.RISCV64.inputBytes (copyPlacement p) u (cachedLength p s) (input p s).base

theorem copy_returned {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (copy : CheckedCopy) (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s)
    {trace : List Discv5.Copy.RISCV64.Access}
    (done : Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s t base) u trace) :
    CopyReturned p s (copyStart p s t base) u base := by
  let start := copyStart p s t base
  have ready := (prepare_copy entry returned fits).2
  have child := copy_entry entry fits ready
  obtain ⟨output, input, resume⟩ := copy_region_arguments ready
  obtain ⟨kept, sp, pc⟩ := copy.abi (copyPlacement p) (copyPC base) start u trace child done
  have safe := copy.memorySafety (copyPlacement p) (copyPC base) start u trace child done
  have correct := copy.reference (copyPlacement p) (copyPC base) start u trace child done
  have outsidePayload (a : Address) (off : ¬(∃ v, (payloadRegion p s).Contains v ∧ p.physical v = a)) :
      u.mem[a.toNat]? = start.mem[a.toNat]? := by
    apply safe.2.2.2.1
    rintro ⟨i, hi, phys⟩
    have initial : Discv5.Copy.RISCV64.pointer start = (payloadRegion p s).base := congrArg Region.base output
    change i < (Discv5.Copy.RISCV64.output start).size at hi
    change a.toNat = (p.physical (Discv5.Copy.RISCV64.pointer start + BitVec.ofNat 64 i)).toNat at phys
    rw [output] at hi
    rw [initial] at phys
    have span := Discv5.Action.RISCV64.region_span (payload_valid entry fits) (off := 0) (n := cachedLength p s) (by simp [payloadRegion])
    have within : (payloadRegion p s).Contains ((payloadRegion p s).base + BitVec.ofNat 64 i) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span i hi
    exact off ⟨_, within, BitVec.eq_of_toNat_eq phys.symm⟩
  have startStack := copy_start_stack_cells entry returned fits
  have rootFrame : Frame p s u := by
    refine ⟨⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans safe.2.2.2.2⟩, ?_,
      ready.frame.present.trans (fun r _ => Discv5.RISCV64.RegistersPresent.copy child done r)⟩
    intro a off
    have excludes : ¬(∃ v, (payloadRegion p s).Contains v ∧ p.physical v = a) := fun ⟨v, own, eq⟩ =>
      off ⟨v, .inr (action_in_buffer entry fits (.inl (payload_subset entry fits own))), eq.symm⟩
    exact (outsidePayload a excludes).trans (ready.frame.outside a off)
  have restoredStack : stackCells p s u := by
    intro a owned
    have excludes : ¬(∃ v, (payloadRegion p s).Contains v ∧ p.physical v = p.physical a) := fun ⟨v, own, eq⟩ =>
      stack_buffer_disjoint entry owned (action_in_buffer entry fits (.inl (payload_subset entry fits own))) eq.symm
    exact (outsidePayload (p.physical a) excludes).trans (startStack a owned)
  refine ⟨pc.trans (congrArg some resume), sp.trans ready.sp, rootFrame, restoredStack, outsidePayload, ?_⟩
  have bytes := correct.1
  unfold Discv5.Copy.RISCV64.disclosed Discv5.Copy.reference at bytes
  change Discv5.Copy.RISCV64.inputBytes (copyPlacement p) u (Discv5.Copy.RISCV64.output start).size
    (Discv5.Copy.RISCV64.output start).base = Discv5.Copy.RISCV64.inputBytes (copyPlacement p) start
      (Discv5.Copy.RISCV64.input start).size (Discv5.Copy.RISCV64.input start).base at bytes
  rw [output, input] at bytes
  exact bytes

theorem copy_run {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (copy : CheckedCopy) (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s) :
    ∃ u trace, Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s t base) u trace ∧ trace.length = 7 * cachedLength p s + 2 ∧
      CopyReturned p s (copyStart p s t base) u base := by
  have ready := (prepare_copy entry returned fits).2
  have child := copy_entry entry fits ready
  obtain ⟨u, trace, done, len⟩ := (copy.termination (copyPlacement p) (copyPC base) (copyStart p s t base) child).1
  rw [(copy_region_arguments ready).1] at len
  exact ⟨u, trace, done, len, copy_returned copy entry returned fits done⟩

end Discv5.EmitRecord.RISCV64
