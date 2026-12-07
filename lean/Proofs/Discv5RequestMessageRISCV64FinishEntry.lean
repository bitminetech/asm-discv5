import Proofs.Discv5RequestMessageRISCV64FinishChecked
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem finish_header_one (value : Address) (small : value.toNat ≤ 37) :
    (MsgFinish.header value).length = 1 := by
  change (RLPHeader.ethlibReference value (0xc0#64)).length = 1
  rw [RLPHeader.ethlibReference_eq value (0xc0#64) (.inr rfl)]
  have within : value.toNat ≤ 55 := by omega
  simp [RLPHeader.reference, RLPHeader.payload, within]

private theorem finish_alignment {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (finishTarget base).toNat % 4 = 0 := by
  unfold finishTarget
  rw [BitVec.toNat_sub_of_le (by change 1280 ≤ base.toNat; have := entry.calleesBelow; omega)]
  change (base.toNat - 1280) % 4 = 0
  have := entry.alignment
  have := entry.calleesBelow
  omega

private theorem code_octet {p : Placement} {initial child : Machine} {base : Address} {r : Region}
    (entry : Entry p initial base) (frame : Frame p initial child) (member : r ∈ code base)
    (i : Nat) (fit : i < r.size) :
    (view p child).byteAt (r.base + BitVec.ofNat 64 i) = (view p initial).byteAt (r.base + BitVec.ofNat 64 i) := by
  have hit := regionSpan (entry.codeValid r member) (offset := i) (width := 1) (by omega) 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hit
  exact stable_unchanged entry frame ⟨r, List.mem_append_left _ member, hit⟩

theorem finish_entry {p : Placement} {initial child : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial child)
    (pc : child.regs.get? .PC = some (finishTarget base))
    (sp : child.regs.get? .x2 = some (stack initial).base)
    (scratchReg : child.regs.get? .x10 = some (scratch initial))
    (kindReg : child.regs.get? .x11 = some (MsgFinish.RISCV64.kind child))
    (endReg : child.regs.get? .x12 = some (source initial + MsgFinish.RISCV64.length child))
    (small : (MsgFinish.RISCV64.length child).toNat ≤ 37)
    (linkReg : child.regs.get? .x1 = some (link child))
    (linkEq : link child = base + 152#64)
    (saved : ∀ i < 13, ∃ value, savedGpr child i = some value) :
    MsgFinish.RISCV64.Entry p child (finishTarget base) := by
  have c0 : callerCode base ∈ code base := by simp [code]
  have c1 : finishCode base ∈ code base := by simp [code]
  have c2 : headerCode base ∈ code base := by simp [code]
  have c3 : copyCode base ∈ code base := by simp [code]
  have pair := entry.codeApart
  have callerApart := (List.pairwise_cons.mp pair).1
  have finishRest := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).2).2
  have finishApart := (List.pairwise_cons.mp finishRest).1
  have headerApart := (List.pairwise_cons.mp (List.pairwise_cons.mp finishRest).2).1
  have h1 : (finishCode base).Disjoint (headerCode base) := finishApart _ (by simp)
  have h2 : (finishCode base).Disjoint (copyCode base) := finishApart _ (by simp)
  have h3 : (headerCode base).Disjoint (copyCode base) := headerApart _ (by simp)
  have spSame : MsgFinish.RISCV64.stackPointer child = (stack initial).base := by
    change (child.regs.get? .x2).getD 0 = _
    rw [sp]
    rfl
  have stackFits : MsgFinish.RISCV64.stack child = nested initial := by
    unfold MsgFinish.RISCV64.stack nested
    rw [spSame]
    change Region.mk ((stackPointer initial - 112#64) - 112#64) 112 = _
    apply congrArg (fun a => (⟨a, 112⟩ : Region))
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    change stackPointer initial + (-112#64 + -112#64) = stackPointer initial - 224#64
    rw [BitVec.sub_eq_add_neg]
    rfl
  have scratchSame : MsgFinish.RISCV64.scratch child = scratch initial := by
    change (child.regs.get? .x10).getD 0 = _
    rw [scratchReg]
    rfl
  have sourceSame : MsgFinish.RISCV64.source child = source initial := congrArg (fun a => a + BitVec.ofNat 64 MsgFinish.payloadOffset) scratchSame
  have destinationSame : MsgFinish.RISCV64.destination child = destination initial :=
    congrArg (fun a => a + BitVec.ofNat 64 MsgFinish.messageOffset) scratchSame
  have inputSize : (MsgFinish.RISCV64.input child).size = (MsgFinish.RISCV64.length child).toNat := rfl
  have outputSmall : (MsgFinish.RISCV64.output child).size ≤ 63 := by
    have short := finish_header_one _ small
    change 24 + 1 + (MsgFinish.header (MsgFinish.RISCV64.length child)).length +
      (MsgFinish.RISCV64.length child).toNat ≤ 63
    rw [short]
    omega
  have inputSubset (a : Address) (inside : (MsgFinish.RISCV64.input child).Contains a) :
      (temporary initial).Contains a := by
    change (MsgFinish.RISCV64.source child).toNat ≤ a.toNat ∧
      a.toNat < (MsgFinish.RISCV64.source child).toNat + _ at inside
    rw [sourceSame] at inside
    change (source initial).toNat ≤ a.toNat ∧ a.toNat < (source initial).toNat + 37
    exact ⟨inside.1, by have bound := inside.2; change a.toNat < (source initial).toNat + (MsgFinish.RISCV64.length child).toNat at bound; omega⟩
  have outputSubset (a : Address) (inside : (MsgFinish.RISCV64.output child).Contains a) :
      (output initial).Contains a := by
    change (MsgFinish.RISCV64.destination child).toNat ≤ a.toNat ∧
      a.toNat < (MsgFinish.RISCV64.destination child).toNat + (MsgFinish.RISCV64.output child).size at inside
    rw [destinationSame] at inside
    change (destination initial).toNat ≤ a.toNat ∧ a.toNat < (destination initial).toNat + 1304
    exact ⟨inside.1, by have bound := inside.2; omega⟩
  have ret : (callerCode base).Contains (link child) := by
    rw [linkEq]
    have span := body_span (off := 152) (width := 1) (entry.codeValid _ c0) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
  have codeMember (a : Address) (inside : MsgFinish.RISCV64.InputCode (finishTarget base) a) :
      inRegion (code base) a := by
    rcases inside with inside | inside | inside
    · exact ⟨finishCode base, c1, inside⟩
    · exact ⟨headerCode base, c2, inside⟩
    · exact ⟨copyCode base, c3, inside⟩
  have nestedOwned : nested initial ∈ owned initial := by simp [owned]
  have outputOwned : output initial ∈ owned initial := by simp [owned]
  have ptemp := (List.pairwise_cons.mp (List.pairwise_cons.mp entry.ownedApart).2).2
  have tApart : (temporary initial).Disjoint (output initial) := (List.pairwise_cons.mp ptemp).1 _ (by simp)
  have nApart : (nested initial).Disjoint (temporary initial) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp entry.ownedApart).2).1 _ (by simp)
  refine ⟨pc, finish_alignment entry, entry.codeValid _ c1, entry.codeValid _ c2, entry.codeValid _ c3,
    ?_, ?_, ?_, ?_, ?_, ?_, h3, spSame.symm ▸ sp, ?_, ?_, ?_, scratchSame.symm ▸ scratchReg,
    kindReg, sourceSame.symm ▸ endReg, ?_, ?_, ?_, ?_, ?_, ?_, linkReg, ?_,
    entry.platform.execGrant _ ⟨callerCode base, c0, ret⟩, ?_, saved,
    finish_boundary entry frame stackFits inputSubset outputSubset⟩
  · unfold finishTarget
    rw [BitVec.toNat_sub_of_le (by change 1280 ≤ base.toNat; have := entry.calleesBelow; omega)]
    change 8144 ≤ base.toNat - 1280
    have := entry.calleesBelow
    omega
  · intro i fit
    exact (code_octet entry frame c1 i (by exact fit)).trans (entry.finishLoaded i fit)
  · intro i fit
    exact (code_octet entry frame c2 i (by change i < 68; change i < 66 at fit; omega)).trans (entry.headerLoaded i fit)
  · intro i
    exact (code_octet entry frame c3 i.val (by exact i.isLt)).trans (entry.copyLoaded i)
  · exact fun a head body => h1 a body head
  · exact fun a copy body => h2 a body copy
  · rw [spSame, stack_nat entry]
    have := entry.stackAligned
    have := entry.stackLower
    omega
  · rw [spSame, stack_nat entry]
    have := entry.stackLower
    omega
  · intro a inStack
    have stackByte : (nested initial).Contains a := stackFits ▸ inStack
    refine ⟨?_, fun h => nApart a stackByte (inputSubset a h)⟩
    intro inCode
    obtain ⟨r, member, covered⟩ := codeMember a inCode
    exact entry.stableApart r (List.mem_append_left _ member) _ nestedOwned a covered stackByte
  · have valid := temporary_valid entry
    change (source initial).toNat + 37 ≤ 2^64 at valid
    change (MsgFinish.RISCV64.source child).toNat + (MsgFinish.RISCV64.length child).toNat ≤ 2^64
    rw [sourceSame]
    omega
  · have bound := entry.scratchBound
    change (scratch initial).toNat + 11016 + 37 < 2^64 at bound
    rw [destinationSame]
    change (scratch initial + 5472#64).toNat + (MsgFinish.RISCV64.output child).size < 2^64
    rw [BitVec.toNat_add, show (5472#64).toNat = 5472 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [destinationSame]
    exact aligned_add entry.scratchAligned (n := 5472) (by decide) (by decide)
  · unfold MsgFinish.fits
    have value := (MsgFinish.RISCV64.length child).isLt
    refine ⟨value, ?_⟩
    have wrap : BitVec.ofNat 64 (MsgFinish.RISCV64.length child).toNat = MsgFinish.RISCV64.length child :=
      by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [wrap, finish_header_one _ small]
    unfold MsgFinish.capacity
    omega
  · exact fun a hi ho => tApart a (inputSubset a hi) (outputSubset a ho)
  · intro a write inside
    obtain ⟨r, member, covered⟩ := codeMember a inside
    exact entry.stableApart r (List.mem_append_left _ member) _ outputOwned a covered (outputSubset a write)
  · rw [linkEq]
    apply aligned_add (n := 152) _ (by decide) (by decide)
    have := entry.alignment
    omega
  · constructor
    · intro inside
      rcases inside with inside | inside | inside
      · exact callerApart (finishCode base) (by simp [code]) _ ret inside
      · exact callerApart (headerCode base) (by simp [code]) _ ret inside
      · exact callerApart (copyCode base) (by simp [code]) _ ret inside
    · intro i fit inside
      have callSpan := body_span (off := 152) (width := 4) (entry.codeValid _ c0) (by decide)
      rw [linkEq] at inside
      exact entry.stableApart _ (List.mem_append_left _ c0) _ nestedOwned _ (callSpan i fit) (stackFits ▸ inside)

end Discv5.RequestMessage.RISCV64
