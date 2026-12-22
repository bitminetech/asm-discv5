import Proofs.Discv5EmitRecordRISCV64Payload

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer word_regs)

set_option Elab.async false
set_option maxRecDepth 4096

def payloadRegion (p : Placement) (s : Machine) : Region := ⟨(outputRegion p s).base + 24#64, cachedLength p s⟩

theorem payload_valid {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) : (payloadRegion p s).Valid := by
  have valid := (action_output_grant entry fits).2.1
  change (outputRegion p s).base.toNat + allocationSize p s ≤ 2^64 at valid
  have enough := (allocation_bounds entry).1
  change ((outputRegion p s).base + 24#64).toNat + cachedLength p s ≤ 2^64
  by_cases noWrap : (outputRegion p s).base.toNat + 24 < 2^64
  · rw [BitVec.toNat_add_of_lt noWrap]
    change (outputRegion p s).base.toNat + 24 + cachedLength p s ≤ 2^64
    omega
  · have empty : cachedLength p s = 0 := by omega
    rw [empty, Nat.add_zero]
    exact Nat.le_of_lt (BitVec.isLt _)

theorem payload_inside {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (own : (payloadRegion p s).Contains a) :
    (outputRegion p s).base.toNat + 24 ≤ a.toNat ∧
    a.toNat < (outputRegion p s).base.toNat + 24 + cachedLength p s := by
  have valid := (action_output_grant entry fits).2.1
  change (outputRegion p s).base.toNat + allocationSize p s ≤ 2^64 at valid
  have enough := (allocation_bounds entry).1
  change ((outputRegion p s).base + 24#64).toNat ≤ a.toNat ∧
    a.toNat < ((outputRegion p s).base + 24#64).toNat + cachedLength p s at own
  have pos : 0 < cachedLength p s := by omega
  have noWrap : (outputRegion p s).base.toNat + (24#64).toNat < 2^64 := by change _ + 24 < _; omega
  rw [BitVec.toNat_add_of_lt noWrap] at own
  exact own

theorem payload_subset {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (own : (payloadRegion p s).Contains a) :
    (outputRegion p s).Contains a := by
  have hit := payload_inside entry fits own
  have room := (allocation_bounds entry).1
  change (outputRegion p s).base.toNat ≤ a.toNat ∧ a.toNat < (outputRegion p s).base.toNat + allocationSize p s
  omega

theorem copy_kept {a t : Machine} (kept : Discv5.Copy.RISCV64.Kept a t) : Kept a t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, Discv5.Action.RISCV64.volatile, Discv5.Bucket.RISCV64.volatile,
    Discv5.Copy.RISCV64.WritableRegister, Bool.false_or, Bool.true_or, Bool.true_eq_false]

structure CopyReady (p : Placement) (s u : Machine) (base : Address) : Prop where
  frame : Frame p s u
  pc : u.regs.get? .PC = some (copyPC base)
  sp : u.regs.get? .x2 = some (stack s).base
  link : u.regs.get? .x1 = some (copyResume base)
  dst : u.regs.get? .x10 = some (payloadRegion p s).base
  src : u.regs.get? .x11 = some (input p s).base
  length : u.regs.get? .x12 = some (lengthWord p s)

theorem copy_region_arguments {p : Placement} {s u : Machine} {base : Address} (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.output u = payloadRegion p s ∧ Discv5.Copy.RISCV64.input u = input p s ∧
      Discv5.Copy.RISCV64.link u = copyResume base := by
  refine ⟨?_, ?_, ?_⟩
  · change Region.mk ((u.regs.get? .x10).getD 0) (((u.regs.get? .x12).getD 0 : Address).toNat) = _
    rw [ready.dst, ready.length]
    rfl
  · change Region.mk ((u.regs.get? .x11).getD 0) (((u.regs.get? .x12).getD 0 : Address).toNat) = _
    rw [ready.src, ready.length]
    rfl
  · change (u.regs.get? .x1).getD 0 = _
    rw [ready.link]
    rfl

theorem copy_boundary {p : Placement} {s u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.LinuxBoundary (copyPlacement p) u (Discv5.Copy.RISCV64.codeRegion (copyPC base))
      (input p s) (payloadRegion p s) := by
  have stable (t : Machine) (kept : Discv5.Copy.RISCV64.Kept u t) (ram : RAMFrame p.ordinary u t) : Stable p s t :=
    ⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans ram⟩
  have text (a : Address) (own : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a) : TextLoan base a :=
    .inr (.inr own)
  have src (a : Address) (own : (input p s).Contains a) : ReadOnly p s a := .inr (.inr (.inr own))
  have dst (a : Address) (own : (payloadRegion p s).Contains a) : CanWrite p s a :=
    .inr (action_in_buffer entry fits (.inl (payload_subset entry fits own)))
  exact {
    user := (ready.frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun t k => entry.platform.profile t (ready.frame.stable.1.trans (copy_kept k))
    fetchRAM := fun t k r a w width span _ =>
      entry.platform.fetch t (stable t k r) a w width (fun i hi => text _ (span i hi))
    inputRAM := fun t k r a own => entry.platform.readByte t (stable t k r) a (.inl (src a own))
    addressUnmasked := fun t k r a own => entry.platform.readAddress t (stable t k r) a (.inl (src a own))
    dataProfile := fun t k r => entry.platform.dataProfile t (stable t k r)
    readGrant := fun a own => entry.platform.readable a (.inl (src a own))
    storeRAM := fun t k r a own => entry.platform.writeByte t (stable t k r) a (dst a own)
    execGrant := fun a own => entry.platform.executable a (text a own)
    writeGrant := fun a own => entry.platform.writable a (dst a own)
    codeOrdinary := fun a own => entry.platform.readNormal a (.inl (text a own))
    inputOrdinary := fun a own => entry.platform.readNormal a (.inr (src a own))
    outputOrdinary := fun a own => entry.platform.normal a (dst a own)
    disjoint := fun a b code out => entry.platform.readBlind a b (.inl (text a code)) (dst b out)
    buffersDisjoint := fun a b input out => entry.platform.readBlind a b (.inr (src a input)) (dst b out)
    distinct := fun a b left right => entry.platform.writeDistinct a b (dst a left) (dst b right) }

theorem copy_resume_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (copyResume base).toNat = base.toNat + 68 := by
  have valid := entry.callerValid
  change base.toNat + 100 ≤ 2^64 at valid
  unfold copyResume
  rw [BitVec.toNat_add]
  change (base.toNat + 68) % 2^64 = base.toNat + 68
  exact Nat.mod_eq_of_lt (by omega)

theorem copy_entry {p : Placement} {s u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) u := by
  obtain ⟨output, input, resumes⟩ := copy_region_arguments ready
  have copyNat : (copyPC base).toNat = base.toNat - 9072 := BitVec.toNat_sub_of_le entry.codeBelow
  have resumeNat := copy_resume_nat entry
  have resumeOwned : (callerCode base).Contains (copyResume base) := by
    change base.toNat ≤ (copyResume base).toNat ∧ (copyResume base).toNat < base.toNat + 100
    omega
  have rootAlign := entry.stackAligned
  have rootLow := entry.stackLower
  have aligned := entry.alignment
  have lower := entry.codeBelow
  refine {
    loaded := ?_
    atEntry := ready.pc
    outputRegister := by change u.regs.get? .x10 = some ((u.regs.get? .x10).getD 0); rw [ready.dst]; rfl
    sourceRegister := by change u.regs.get? .x11 = some ((u.regs.get? .x11).getD 0); rw [ready.src]; rfl
    lengthRegister := by change u.regs.get? .x12 = some ((u.regs.get? .x12).getD 0); rw [ready.length]; rfl
    linkRegister := resumes.symm ▸ ready.link
    imageFit := entry.copyValid
    inputFit := input.symm ▸ entry.inputValid
    bufferDisjoint := ?_
    outputFit := output.symm ▸ payload_valid entry fits
    virtualDisjoint := ?_
    codeAligned := by rw [copyNat]; omega
    stack := ⟨_, ready.sp, by rw [stack_nat entry]; omega⟩
    linkAligned := halfword_aligned_of_toNat _ (by rw [resumes, resumeNat]; omega)
    linkExecutable := resumes.symm ▸ entry.platform.executable _ (.inl resumeOwned)
    returnOutside := ?_
    ram := by rw [input, output]; exact copy_boundary entry fits ready }
  · intro i
    have fit : i.val < 20 := by
      have size : Discv5.Copy.RISCV64.imageBytes.length ≤ 20 := by decide
      exact Nat.lt_of_lt_of_le i.isLt size
    have span := Discv5.Action.RISCV64.region_span entry.copyValid (off := i.val) (n := 1) (by change i.val + 1 ≤ 20; omega)
    have owns := span 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at owns
    exact (read_unchanged entry ready.frame (.inl (.inr (.inr owns)))).trans (entry.copyLoaded i)
  · rw [input, output]
    intro a src dst
    have own := action_in_buffer entry fits (.inl (payload_subset entry fits dst))
    exact (entry.bufferApart a own).2 (.inr (.inr (.inr src)))
  · rw [output]
    intro a text dst
    have own := action_in_buffer entry fits (.inl (payload_subset entry fits dst))
    exact (entry.bufferApart a own).1 (.inr (.inr text))
  · rw [resumes]
    intro inside
    change (copyPC base).toNat ≤ (copyResume base).toNat ∧ (copyResume base).toNat < (copyPC base).toNat + 20 at inside
    rw [copyNat, resumeNat] at inside
    omega

def payloadTrace (p : Placement) (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [event base 21, event base 22 (publishedLengthAddress p s), event base 23, event base 24, event base 25, event base 26]

def copyStart (p : Placement) (s t : Machine) (base : Address) : Machine :=
  let write := storedLength p s (afterBranch base t 22) base
  entered (copyArguments p s write base) (copyPC base) (copyResume base)

set_option linter.unusedSimpArgs false in
theorem prepare_copy {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s) :
    BodyReplay base (link s) t (payloadTrace p s base) (copyStart p s t base) ∧ CopyReady p s (copyStart p s t base) base := by
  let branch := afterBranch base t 22
  let wrote := storedLength p s branch base
  have outcome := action_invocation_result entry returned
  rw [if_pos fits] at outcome
  have branchRun := output_branch entry (action_frame entry returned) returned.pc outcome.1
  dsimp only at branchRun
  rw [if_neg (nonzero_action_output entry fits)] at branchRun
  have out : branch.regs.get? .x10 = some (outputRegion p s).base := by
    simpa (config := {decide := true}) only [branch, afterBranch, read_put_other] using outcome.1
  have cached : branch.regs.get? .x18 = some (lengthWord p s) := by
    simpa (config := {decide := true}) only [branch, afterBranch, read_put_other] using returned.length
  obtain ⟨written, writtenFrame⟩ := store_length entry fits branchRun.2 (read_put _ _ _) out cached
  have wroteOut : wrote.regs.get? .x10 = some (outputRegion p s).base := by
    simpa (config := {decide := true}) only [wrote, storedLength, prepared, word_regs, read_put_other] using out
  have wroteSrc : wrote.regs.get? .x9 = some (stateAddress p s) := by
    simpa (config := {decide := true}) only [wrote, storedLength, branch, afterBranch, prepared, word_regs,
      read_put_other] using returned.state
  have wroteLength : wrote.regs.get? .x18 = some (lengthWord p s) := by
    simpa (config := {decide := true}) only [wrote, storedLength, prepared, word_regs, read_put_other] using cached
  obtain ⟨arguments, argsFrame, argsPC⟩ := copy_arguments entry writtenFrame (read_put _ _ _) wroteOut wroteSrc wroteLength
  obtain ⟨jumped, frame, pc, resume⟩ := copy_jump entry argsFrame argsPC
  refine ⟨branchRun.1.append (written.append (arguments.append jumped)), ⟨frame, pc, ?_, resume, ?_, ?_, ?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [copyStart, entered, copyArguments, storedLength, afterBranch, writeAdvance,
      prepared, Gpr.write, word_regs, read_put_other, read_put, returned.sp, payloadRegion]

end Discv5.EmitRecord.RISCV64
