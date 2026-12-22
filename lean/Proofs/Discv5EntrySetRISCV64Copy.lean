import Proofs.Discv5EntrySetRISCV64Data
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

private theorem copy_keep (r : Register) (stays : volatile r = false) :
    Discv5.Copy.RISCV64.WritableRegister r = false := by
  cases r <;> first | rfl | contradiction

theorem Frame.copy {p : Placement} {s before after : Machine} (frame : Frame p s before)
    (present : Discv5.RISCV64.RegistersPresent before after)
    (kept : Discv5.Copy.RISCV64.Kept before after)
    (metadata : RAMFrame p.ordinary before after)
    (inTable : ∀ i < (Discv5.Copy.RISCV64.output before).size,
      Writable s (Discv5.Copy.RISCV64.pointer before + BitVec.ofNat 64 i))
    (outside : ∀ phys, ¬Discv5.Copy.RISCV64.outputBacking (copyPlacement p) before phys →
      after.mem[phys]? = before.mem[phys]?) : Frame p s after := by
  refine ⟨⟨frame.stable.1.trans ⟨fun g stays => kept.protectedRegisters g (copy_keep g stays),
    kept.tags, kept.effects, kept.counter, kept.choice⟩, frame.stable.2.trans metadata⟩, ?_, frame.present.trans present⟩
  intro a untouched
  have bound := outside a.toNat (by
    rintro ⟨i, within, same⟩
    exact untouched ⟨_, inTable i within, (BitVec.eq_of_toNat_eq same)⟩)
  exact bound.trans (frame.outside a untouched)

private theorem in_region {base : Address} {size off : Nat}
    (valid : (Region.mk base size).Valid) (bound : off < size) :
    (Region.mk base size).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat + size ≤ 2^64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  omega

theorem copy_loaded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) :
    Loaded p t (copyPC base) Discv5.Copy.Image.riscv64 := by
  intro i hi
  have inside : Text base (copyPC base + BitVec.ofNat 64 i) := by
    refine ⟨copyCode base, by simp [text], ?_⟩
    exact in_region (entry.textValid (copyCode base) (by simp [text])) hi
  exact (code_unchanged entry frame inside).trans (entry.copyLoaded i hi)

open Discv5.Copy.RISCV64 in
theorem copy_entry {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine} {base src dst : Address} {offset size : Nat}
    (entry : Entry p s base) (frame : Frame p s t) (pc : t.regs.get? .PC = some (copyPC base))
    (toReg : t.regs.get? .x10 = some dst) (fromReg : t.regs.get? .x11 = some src)
    (lengthReg : t.regs.get? .x12 = some (BitVec.ofNat 64 size))
    (returnReg : t.regs.get? .x1 = some (resumePC base offset))
    (returnExec : p.executable (resumePC base offset))
    (returnOutside : ¬(copyCode base).Contains (resumePC base offset))
    (alignedCopy : (copyPC base).toNat % 4 = 0)
    (alignedReturn : (resumePC base offset).toNat % 2 = 0)
    (stack : ∃ sp, t.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0)
    (lengthFit : size < 2^64) (sourceFit : (⟨src, size⟩ : Region).Valid)
    (destinationFit : (⟨dst, size⟩ : Region).Valid)
    (separate : (⟨src, size⟩ : Region).Disjoint ⟨dst, size⟩)
    (sourceGrant : ∀ a, (⟨src, size⟩ : Region).Contains a → Readable s a)
    (destinationGrant : ∀ a, (⟨dst, size⟩ : Region).Contains a → Writable s a) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) t := by
  have inputEq : Discv5.Copy.RISCV64.input t = ⟨src, size⟩ := by
    simp [Discv5.Copy.RISCV64.input, sourcePointer, Discv5.Copy.RISCV64.count, fromReg, lengthReg,
      Nat.mod_eq_of_lt lengthFit]
  have outputEq : output t = ⟨dst, size⟩ := by
    simp [output, pointer, Discv5.Copy.RISCV64.count, toReg, lengthReg,
      Nat.mod_eq_of_lt lengthFit]
  have back : Discv5.Copy.RISCV64.link t = resumePC base offset := by
    simp [Discv5.Copy.RISCV64.link, returnReg]
  have valid : (copyCode base).Valid := entry.textValid _ (by simp [text])
  have childText (address : Address) (inside : (copyCode base).Contains address) :
      Text base address := ⟨_, by simp [text], inside⟩
  refine ⟨?_, pc, ?_, ?_, ?_, back ▸ returnReg, valid, inputEq.symm ▸ sourceFit,
    ?_, outputEq.symm ▸ destinationFit, ?_, alignedCopy, stack,
    back ▸ halfword_aligned_of_toNat _ alignedReturn, ?_, ?_, ?_⟩
  · intro i
    have fit : i.val < Discv5.Copy.Image.riscv64.length := by
      have hi := i.isLt
      change i.val < (Discv5.Copy.Image.riscv64.map UInt8.toBitVec).length at hi
      rwa [List.length_map] at hi
    have h := copy_loaded entry frame i.val fit
    simpa only [copyPlacement, virtualMemory, Discv5.Bucket.RISCV64.view, imageBytes,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem fit, Option.getD_some, List.getElem_map] using h
  · simpa [pointer, toReg] using toReg
  · simpa [sourcePointer, fromReg] using fromReg
  · simpa [Discv5.Copy.RISCV64.count, lengthReg] using lengthReg
  · rw [inputEq, outputEq]
    exact separate
  · rw [outputEq]
    intro a code dst
    exact entry.platform.codeSeparate a a (destinationGrant _ dst) (childText _ code) rfl
  · rw [back]
    exact returnExec
  · rw [back]
    exact returnOutside
  · rw [inputEq, outputEq]
    have user : t.regs.get? .cur_privilege = some .User :=
      (frame.stable.1.registers _ rfl).trans entry.platform.user
    have stable (u : Machine) (kept : Discv5.Copy.RISCV64.Kept t u)
        (metadata : RAMFrame p.ordinary t u) : Stable p s u :=
      ⟨frame.stable.1.trans ⟨fun r h => kept.protectedRegisters r (copy_keep r h), kept.tags, kept.effects,
        kept.counter, kept.choice⟩, frame.stable.2.trans metadata⟩
    have profile (u : Machine) (kept : Discv5.Copy.RISCV64.Kept t u) :
        (currentlyEnabled .Ext_Zca).run u = .ok true u ∧
          (currentlyEnabled .Ext_Zicfilp).run u = .ok false u := by
      have glue : Kept t u := ⟨fun r h => kept.protectedRegisters r (copy_keep r h), kept.tags,
        kept.effects, kept.counter, kept.choice⟩
      have config := entry.platform.profile u (frame.stable.1.trans glue)
      exact ⟨config.1, config.2.1⟩
    refine ⟨user, profile, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u kept metadata a n width span _
      exact entry.platform.fetch u (stable u kept metadata) a n width
        (fun i hi => ⟨copyCode base, by simp [text], span i hi⟩)
    · intro u kept metadata a inside
      exact entry.platform.readByte u (stable u kept metadata) a (sourceGrant a inside)
    · intro u kept metadata a inside
      exact entry.platform.addressUnmasked u (stable u kept metadata) a (sourceGrant a inside)
    · intro u kept metadata
      exact entry.platform.dataProfile u (stable u kept metadata)
    · intro a inside
      exact (entry.platform.readGrant a (sourceGrant a inside)).1
    · intro u kept metadata a inside
      exact entry.platform.writeByte u (stable u kept metadata) a (destinationGrant a inside)
    · intro a inside
      exact (entry.platform.execGrant a (childText a inside)).1
    · intro a inside
      exact (entry.platform.writeGrant a (destinationGrant a inside)).1
    · intro a inside
      exact (entry.platform.execGrant a (childText a inside)).2
    · intro a inside
      exact (entry.platform.readGrant a (sourceGrant a inside)).2
    · intro a inside
      exact (entry.platform.writeGrant a (destinationGrant a inside)).2
    · intro a b text data equality
      exact entry.platform.codeSeparate b a (destinationGrant b data) (childText a text) equality.symm
    · intro a b read write equality
      have apart : b ≠ a := fun h => separate a read (h ▸ write)
      exact entry.platform.backingSeparate b a apart (destinationGrant b write)
        (.inl (sourceGrant a read)) equality.symm
    · intro a b left right equal
      by_cases same : a = b
      · exact same
      · exact (entry.platform.backingSeparate a b same (destinationGrant a left)
          (.inr (destinationGrant b right)) equal).elim


structure CopyEffect (p : Placement) (s before after : Machine) (src dst : Address) (n : Nat) : Prop where
  frame : Frame p s after
  stack : after.regs.get? .x2 = before.regs.get? .x2
  registers : ∀ r, Discv5.Copy.RISCV64.WritableRegister r = false → after.regs.get? r = before.regs.get? r
  writes : ∀ j < n, (view p after).byteAt (dst + BitVec.ofNat 64 j) =
    (view p before).byteAt (src + BitVec.ofNat 64 j)
  outside : ∀ a, ¬(⟨dst, n⟩ : Region).Contains a → (Readable s a ∨ Writable s a) →
    after.mem[(p.physical a).toNat]? = before.mem[(p.physical a).toNat]?

private theorem inputBytes_byte {p : Placement} {s : Machine} {a : Address} {n j : Nat} (h : j < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[j]? = some ((view p s).byteAt (a + BitVec.ofNat 64 j)) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes]; rfl
    | succ j =>
      rw [Discv5.Copy.RISCV64.inputBytes, List.getElem?_cons_succ, ih (by omega)]
      rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1+j) from address_offset a 1 j,
        Nat.add_comm 1 j]


/-- The direct linked call is supplied by the independently checked copy contract. -/
theorem checked_copy_call {p : Placement} {initial before : Machine} {base : Address} {offset : Nat}
    (checked : Equal Discv5.Copy.RISCV64.requirements)
    (child : Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyPC base) before)
    (linked : offset ∈ callOffsets) (away : copyPC base ≠ link initial)
    (returnReg : before.regs.get? .x1 = some (resumePC base offset)) :
    ∃ after trace, Replay base (link initial) before (trace.map copyAccess) after ∧
      Discv5.Copy.RISCV64.Call (copyPC base) before after trace ∧
      after.regs.get? .PC = some (resumePC base offset) ∧
      trace.length = 7 * (Discv5.Copy.RISCV64.output before).size + 2 := by
  obtain ⟨after, trace, call, bound⟩ := (checked.termination (copyPlacement p) (copyPC base) before child).1
  have continuation : Discv5.Copy.RISCV64.link before = resumePC base offset := by
    simp [Discv5.Copy.RISCV64.link, returnReg]
  have returned : after.regs.get? .PC = some (resumePC base offset) := by
    simpa [continuation] using call.returns
  have run := Replay.copy offset linked child.atEntry away returnReg call returned (.done after)
  exact ⟨after, trace, by simpa using run, call, returned, bound⟩

theorem run_copy_count {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) (frame : Frame p s before)
    (linked : offset ∈ callOffsets)
    (away : copyPC base ≠ link s)
    (returnExec : p.executable (resumePC base offset))
    (returnOutside : ¬(copyCode base).Contains (resumePC base offset))
    (alignedCopy : (copyPC base).toNat % 4 = 0)
    (alignedReturn : (resumePC base offset).toNat % 2 = 0)
    (atPC : before.regs.get? .PC = some (copyPC base))
    (toReg : before.regs.get? .x10 = some dst) (fromReg : before.regs.get? .x11 = some src)
    (lengthReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (returnReg : before.regs.get? .x1 = some (resumePC base offset))
    (stackReg : before.regs.get? .x2 = some (stack s).base)
    (width : n < 2^64) (srcFit : (⟨src, n⟩ : Region).Valid) (dstFit : (⟨dst, n⟩ : Region).Valid)
    (disjoint : (⟨src, n⟩ : Region).Disjoint ⟨dst, n⟩)
    (reads : ∀ a, (⟨src, n⟩ : Region).Contains a → Readable s a)
    (writes : ∀ a, (⟨dst, n⟩ : Region).Contains a → Writable s a) :
    ∃ trace after, Replay base (link s) before trace after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n ∧ trace.length = 7 * n + 2 := by
  have alignment : (stack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame atPC toReg fromReg lengthReg returnReg returnExec returnOutside
    alignedCopy alignedReturn ⟨_, stackReg, alignment⟩ width srcFit dstFit disjoint reads writes
  obtain ⟨after, trace, run, call, done, childLength⟩ :=
    checked_copy_call checked child linked away returnReg
  have result := checked.reference (copyPlacement p) (copyPC base) before after trace child call
  have abi := checked.abi (copyPlacement p) (copyPC base) before after trace child call
  have safety := checked.memorySafety (copyPlacement p) (copyPC base) before after trace child call
  have copied := result.1
  have kept := abi.1
  have sp := abi.2.1
  have outside := safety.2.2.2.1
  have metadata := safety.2.2.2.2
  have pointer : Discv5.Copy.RISCV64.pointer before = dst := by simp [Discv5.Copy.RISCV64.pointer, toReg]
  have source : Discv5.Copy.RISCV64.sourcePointer before = src := by simp [Discv5.Copy.RISCV64.sourcePointer, fromReg]
  have size : (Discv5.Copy.RISCV64.count before).toNat = n := by
    simp [Discv5.Copy.RISCV64.count, lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
  have outputSize : (Discv5.Copy.RISCV64.output before).size = n := size
  have inputSize : (Discv5.Copy.RISCV64.input before).size = n := size
  have exactBytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) after n dst =
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) before n src := by
    unfold Discv5.Copy.RISCV64.disclosed at copied
    rwa [pointer, source, outputSize, inputSize] at copied
  have inTable : ∀ j < (Discv5.Copy.RISCV64.output before).size,
      Writable s (Discv5.Copy.RISCV64.pointer before + BitVec.ofNat 64 j) := by
    rw [pointer, outputSize]
    exact fun j fit => writes _ (offset_in_region dstFit fit)
  refine ⟨trace.map copyAccess, after, run, done, ⟨frame.copy (.copy child call) kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩, by simpa [outputSize] using childLength⟩
  · intro j fit
    have same := congrArg (fun bytes : List (BitVec 8) => bytes[j]?) exactBytes
    dsimp only at same
    rw [inputBytes_byte fit, inputBytes_byte fit] at same
    exact Option.some.inj same
  · intro a external legal
    apply outside
    rintro ⟨j, fits, alias⟩
    rw [outputSize] at fits
    rw [pointer] at alias
    have covered : (⟨dst, n⟩ : Region).Contains (dst + BitVec.ofNat 64 j) := offset_in_region dstFit fits
    have apart : dst + BitVec.ofNat 64 j ≠ a := by
      intro same
      exact external (same ▸ covered)
    exact entry.platform.backingSeparate _ _ apart (writes _ covered) legal
      (BitVec.eq_of_toNat_eq alias.symm)


end Discv5.EntrySet.RISCV64
