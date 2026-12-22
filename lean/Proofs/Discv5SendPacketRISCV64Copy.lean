import Proofs.Discv5SendPacketRISCV64Slices

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer word_regs)

set_option Elab.async false
set_option maxRecDepth 4096

theorem copy_kept {a t : Machine} (kept : Discv5.Copy.RISCV64.Kept a t) : Kept a t := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r fixed
  apply kept.protectedRegisters
  cases r <;> simp_all only [volatile, Discv5.Action.RISCV64.volatile, Discv5.Bucket.RISCV64.volatile,
    Discv5.Copy.RISCV64.WritableRegister, Bool.false_or, Bool.true_or, Bool.true_eq_false]

structure CopyReady (p : Placement) (s u : Machine) (base : Address)
    (source output : Region) (resume : Address) : Prop where
  frame : Frame p s u
  pc : u.regs.get? .PC = some (copyPC base)
  sp : u.regs.get? .x2 = some (stack s).base
  link : u.regs.get? .x1 = some resume
  dst : u.regs.get? .x10 = some output.base
  src : u.regs.get? .x11 = some source.base
  length : u.regs.get? .x12 = some (BitVec.ofNat 64 source.size)

structure CopyLoans (p : Placement) (s : Machine) (base : Address)
    (source output : Region) (resume : Address) : Prop where
  sourceRead : ∀ a, source.Contains a → ReadOnly p s a
  destinationWrite : ∀ a, output.Contains a → (outputRegion p s).Contains a
  sourceValid : source.Valid
  destinationValid : output.Valid
  sameSize : source.size = output.size
  lengthSmall : source.size < 2^64
  continuation : (callerCode base).Contains resume
  continuationAligned : resume.toNat % 2 = 0

theorem copy_region_arguments {p : Placement} {s u : Machine} {base resume : Address} {source output : Region}
    (ready : CopyReady p s u base source output resume) (loans : CopyLoans p s base source output resume) :
    Discv5.Copy.RISCV64.output u = output ∧ Discv5.Copy.RISCV64.input u = source ∧
      Discv5.Copy.RISCV64.link u = resume := by
  have bound := loans.lengthSmall
  have size : (BitVec.ofNat 64 source.size).toNat = source.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  refine ⟨?_, ?_, ?_⟩
  · change Region.mk ((u.regs.get? .x10).getD 0) (((u.regs.get? .x12).getD 0 : Address).toNat) = _
    rw [ready.dst, ready.length, Option.getD_some, Option.getD_some, size, loans.sameSize]
  · change Region.mk ((u.regs.get? .x11).getD 0) (((u.regs.get? .x12).getD 0 : Address).toNat) = _
    rw [ready.src, ready.length, Option.getD_some, Option.getD_some, size]
  · change (u.regs.get? .x1).getD 0 = _
    rw [ready.link]
    rfl

theorem copy_boundary {p : Placement} {s u : Machine} {actual : Nat} {base resume : Address} {source output : Region}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s u base source output resume) (loans : CopyLoans p s base source output resume) :
    Discv5.Copy.RISCV64.LinuxBoundary (copyPlacement p) u (Discv5.Copy.RISCV64.codeRegion (copyPC base))
      source output := by
  have stable (t : Machine) (kept : Discv5.Copy.RISCV64.Kept u t) (ram : RAMFrame p.ordinary u t) : Stable p s t :=
    ⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans ram⟩
  have text (a : Address) (own : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Contains a) : TextLoan base a :=
    .inr (.inr own)
  have src (a : Address) (own : source.Contains a) : ReadOnly p s a := loans.sourceRead a own
  have dst (a : Address) (own : output.Contains a) : CanWrite p s a :=
    .inr (action_in_buffer entry fits (.inl (loans.destinationWrite _ own)))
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

theorem copy_entry {p : Placement} {s u : Machine} {actual : Nat} {base resume : Address} {source output : Region}
    (entry : Entry p actual s base) (fits : Fits p s) (ready : CopyReady p s u base source output resume) (loans : CopyLoans p s base source output resume) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) u := by
  obtain ⟨atOutput, input, resumes⟩ := copy_region_arguments ready loans
  have copyNat : (copyPC base).toNat = base.toNat - 5696 := BitVec.toNat_sub_of_le entry.codeBelow
  have resumeOwned := loans.continuation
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
    inputFit := input.symm ▸ loans.sourceValid
    bufferDisjoint := ?_
    outputFit := atOutput.symm ▸ loans.destinationValid
    virtualDisjoint := ?_
    codeAligned := by rw [copyNat]; omega
    stack := ⟨_, ready.sp, by rw [stack_nat entry]; omega⟩
    linkAligned := halfword_aligned_of_toNat _ (resumes.symm ▸ loans.continuationAligned)
    linkExecutable := resumes.symm ▸ entry.platform.executable _ (.inl resumeOwned)
    returnOutside := ?_
    ram := by rw [input, atOutput]; exact copy_boundary entry fits ready loans }
  · intro i
    have fit : i.val < 20 := by
      have size : Discv5.Copy.RISCV64.imageBytes.length ≤ 20 := by decide
      exact Nat.lt_of_lt_of_le i.isLt size
    have span := Discv5.Action.RISCV64.region_span entry.copyValid (off := i.val) (n := 1) (by change i.val + 1 ≤ 20; omega)
    have owns := span 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at owns
    exact (read_unchanged entry ready.frame (.inl (.inr (.inr owns)))).trans (entry.copyLoaded i)
  · rw [input, atOutput]
    intro a src dst
    have own := action_in_buffer entry fits (.inl (loans.destinationWrite _ dst))
    exact (entry.bufferApart a own).2 (loans.sourceRead _ src)
  · rw [atOutput]
    intro a text dst
    have own := action_in_buffer entry fits (.inl (loans.destinationWrite _ dst))
    exact (entry.bufferApart a own).1 (.inr (.inr text))
  · rw [resumes]
    intro inside
    have here := resumeOwned
    change base.toNat ≤ resume.toNat ∧ resume.toNat < base.toNat + 124 at here
    change (copyPC base).toNat ≤ resume.toNat ∧ resume.toNat < (copyPC base).toNat + 20 at inside
    rw [copyNat] at inside
    omega

end Discv5.SendPacket.RISCV64
