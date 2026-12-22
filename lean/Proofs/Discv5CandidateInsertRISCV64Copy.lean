import Proofs.Discv5CandidateInsertRISCV64ReadOnly
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unnecessarySimpa false

private theorem copy_keep (r : Register) (stays : writableRegister r = false) :
    Discv5.Copy.RISCV64.WritableRegister r = false := by
  cases r <;> first | rfl | contradiction

theorem Frame.copy {p : Placement} {s before after : Machine} (frame : Frame p s before)
    (kept : Discv5.Copy.RISCV64.Kept before after)
    (metadata : RAMFrame p.ordinary before after)
    (inTable : ∀ i < (Discv5.Copy.RISCV64.output before).size,
      Writable s (Discv5.Copy.RISCV64.pointer before + BitVec.ofNat 64 i))
    (outside : ∀ phys, ¬Discv5.Copy.RISCV64.outputBacking (copyPlacement p) before phys →
      after.mem[phys]? = before.mem[phys]?) : Frame p s after := by
  refine ⟨⟨frame.stable.1.trans ⟨fun g stays => kept.protectedRegisters g (copy_keep g stays),
    kept.tags, kept.effects, kept.counter, kept.choice⟩, frame.stable.2.trans metadata⟩, ?_,
    (kept.protectedRegisters .x13 rfl).trans frame.a3,(kept.protectedRegisters .x14 rfl).trans frame.a4⟩
  intro a untouched
  have bound := outside a.toNat (by
    rintro ⟨i, within, same⟩
    exact untouched ⟨_, inTable i within, (BitVec.eq_of_toNat_eq same).symm⟩)
  exact bound.trans (frame.outside a untouched)

open Discv5.Copy.RISCV64 in
theorem copy_entry {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine} {base src dst : Address} {offset size : Nat}
    (entry : Entry p s base) (frame : Frame p s t) (linked : (offset, Callee.copy) ∈ calls)
    (pc : t.regs.get? .PC = some (childPC base .copy))
    (toReg : t.regs.get? .x10 = some dst) (fromReg : t.regs.get? .x11 = some src)
    (lengthReg : t.regs.get? .x12 = some (BitVec.ofNat 64 size))
    (returnReg : t.regs.get? .x1 = some (resumePC base offset))
    (stack : ∃ sp, t.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0)
    (lengthFit : size < 2^64) (sourceFit : (⟨src, size⟩ : Region).Valid)
    (destinationFit : (⟨dst, size⟩ : Region).Valid)
    (separate : (⟨src, size⟩ : Region).Disjoint ⟨dst, size⟩)
    (sourceGrant : ∀ a, (⟨src, size⟩ : Region).Contains a → Readable p s a)
    (destinationGrant : ∀ a, (⟨dst, size⟩ : Region).Contains a → Writable s a) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) t := by
  have inputEq : input t = ⟨src, size⟩ := by
    simp [input, sourcePointer, Discv5.Copy.RISCV64.count, fromReg, lengthReg,
      Nat.mod_eq_of_lt lengthFit]
  have outputEq : output t = ⟨dst, size⟩ := by
    simp [output, pointer, Discv5.Copy.RISCV64.count, toReg, lengthReg,
      Nat.mod_eq_of_lt lengthFit]
  have back : Discv5.Copy.RISCV64.link t = resumePC base offset := by
    simp [Discv5.Copy.RISCV64.link, returnReg]
  have valid : (childCode base .copy).Valid := entry.textValid _ (child_code_listed base .copy)
  have childText (address : Address) (inside : (childCode base .copy).Contains address) :
      InputCode base address := ⟨_, child_code_listed base .copy, inside⟩
  refine ⟨?_, pc, ?_, ?_, ?_, back ▸ returnReg, valid, inputEq.symm ▸ sourceFit,
    ?_, outputEq.symm ▸ destinationFit, ?_, child_aligned entry .copy, stack,
    back ▸ resume_halfword entry linked, ?_, ?_, ?_⟩
  · intro i
    have fit : i.val < Discv5.Copy.Image.riscv64.length := by
      have hi := i.isLt
      change i.val < (Discv5.Copy.Image.riscv64.map UInt8.toBitVec).length at hi
      rwa [List.length_map] at hi
    have h := child_loaded entry frame .copy i.val fit
    simpa only [copyPlacement, virtualMemory, view, childImage, imageBytes,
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
    exact (entry.platform.execGrant _ ⟨_, code_listed base, resume_inside entry linked⟩).1
  · rw [back]
    exact resume_outside_child entry linked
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
      exact entry.platform.fetchRam u (stable u kept metadata) a n width
        ⟨childCode base .copy, child_code_listed base .copy, span⟩
    · intro u kept metadata a inside
      exact entry.platform.bytesRam u (stable u kept metadata) a (sourceGrant a inside)
    · intro u kept metadata a inside
      exact entry.platform.addressUnmasked u (stable u kept metadata) a (sourceGrant a inside)
    · intro u kept metadata
      exact entry.platform.dataProfile u (stable u kept metadata)
    · intro a inside
      exact (entry.platform.readGrant a (sourceGrant a inside)).1
    · intro u kept metadata a inside
      exact entry.platform.byteWriteRam u (stable u kept metadata) a (destinationGrant a inside)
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

end Discv5.CandidateInsert.RISCV64
