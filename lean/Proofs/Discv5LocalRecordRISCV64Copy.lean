import Proofs.Discv5LocalRecordRISCV64Arguments

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer word_regs)

set_option Elab.async false
set_option maxRecDepth 4096

theorem payload_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) : (payload p s).Valid := by
  have bound := entry.bufferValid
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  change (bufferRoot s + 24#64).toNat + originSize p s ≤ 2^64
  by_cases native : (bufferRoot s).toNat + 24 < 2^64
  · rw [BitVec.toNat_add_of_lt native]
    change (bufferRoot s).toNat + 24 + originSize p s ≤ 2^64
    omega
  · have empty : originSize p s = 0 := by omega
    rw [empty, Nat.add_zero]
    exact Nat.le_of_lt (BitVec.isLt _)

theorem payload_subset {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (fits : Fits p s) (own : (payload p s).Contains a) :
    (bufferLoan p s).Contains a := by
  have bound := entry.bufferValid
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  change (bufferRoot s + 24#64).toNat ≤ a.toNat ∧
    a.toNat < (bufferRoot s + 24#64).toNat + originSize p s at own
  have positive : 0 < originSize p s := by omega
  have p24 : (bufferRoot s).toNat + (24#64).toNat < 2^64 := by change _ + 24 < _; omega
  have p8 : (bufferRoot s).toNat + (8#64).toNat < 2^64 := by change _ + 8 < _; omega
  rw [BitVec.toNat_add_of_lt p24] at own
  change (bufferRoot s + 8#64).toNat ≤ a.toNat ∧
    a.toNat < (bufferRoot s + 8#64).toNat + (bufferSize p s - 8)
  rw [BitVec.toNat_add_of_lt p8]
  change _ + 8 ≤ _ ∧ _ < _ + 8 + (bufferSize p s - 8)
  change _ + 24 ≤ _ ∧ _ < _ + 24 + originSize p s at own
  omega

theorem copy_kept {a t : Machine} (kept : Discv5.Copy.RISCV64.Kept a t) : Kept a t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, Discv5.Action.RISCV64.volatile, Discv5.Bucket.RISCV64.volatile,
    Discv5.Copy.RISCV64.WritableRegister, Bool.false_or, Bool.true_or, Bool.true_eq_false]

theorem copy_region_arguments {p : Placement} {s u : Machine} {base : Address} (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.output u = payload p s ∧ Discv5.Copy.RISCV64.input u = origin p s ∧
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

theorem copy_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.LinuxBoundary (copyPlacement p) u (Discv5.Copy.RISCV64.codeRegion (copyPC base))
      (origin p s) (payload p s) := by
  have stable (t : Machine) (kept : Discv5.Copy.RISCV64.Kept u t) (ram : RAMFrame p.ordinary u t) : Stable p s t :=
    ⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans ram⟩
  have text (a : Address) (own : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a) : TextLoan base a :=
    .inr own
  have src (a : Address) (own : (origin p s).Contains a) : ReadOnly p s a := .inr (.inr own)
  have dst (a : Address) (own : (payload p s).Contains a) : CanWrite p s a :=
    .inr (payload_subset entry fits own)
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

theorem copy_resume_nat {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (copyResume base).toNat = base.toNat + 78 := by
  have valid := entry.callerValid
  change base.toNat + 112 ≤ 2^64 at valid
  change (base + 78#64).toNat = _
  rw [BitVec.toNat_add]
  change (base.toNat + 78) % 2^64 = base.toNat + 78
  exact Nat.mod_eq_of_lt (by omega)

theorem copy_entry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (ready : CopyReady p s u base) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) u := by
  obtain ⟨output, input, resumes⟩ := copy_region_arguments ready
  have copyNat : (copyPC base).toNat = base.toNat - 2352 := BitVec.toNat_sub_of_le entry.codeBelow
  have resumeNat := copy_resume_nat entry
  have resumeOwned : (callerCode base).Contains (copyResume base) := by
    change base.toNat ≤ (copyResume base).toNat ∧ (copyResume base).toNat < base.toNat + 112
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
    inputFit := input.symm ▸ entry.originValid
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
    exact (read_unchanged entry ready.frame (.inl (.inr owns))).trans (entry.copyLoaded i)
  · rw [input, output]
    intro a src dst
    have own := payload_subset entry fits dst
    exact (entry.bufferApart a own).2 (.inr (.inr src))
  · rw [output]
    intro a text dst
    have own := payload_subset entry fits dst
    exact (entry.bufferApart a own).1 (.inr text)
  · rw [resumes]
    intro inside
    change (copyPC base).toNat ≤ (copyResume base).toNat ∧ (copyResume base).toNat < (copyPC base).toNat + 20 at inside
    rw [copyNat, resumeNat] at inside
    omega

end Discv5.LocalRecord.RISCV64
