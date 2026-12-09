import Proofs.Discv5CandidateInsertRISCV64Capacity
import Proofs.Discv5CandidateInsertRISCV64Copy

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

structure CopyEffect (p : Placement) (s before after : Machine) (src dst : Address) (n : Nat) : Prop where
  frame : Frame p s after
  stack : after.regs.get? .x2 = before.regs.get? .x2
  registers : ∀ r, Discv5.Copy.RISCV64.WritableRegister r = false → after.regs.get? r = before.regs.get? r
  writes : ∀ j < n, (view p after).byteAt (dst + BitVec.ofNat 64 j) =
    (view p before).byteAt (src + BitVec.ofNat 64 j)
  outside : ∀ a, ¬(⟨dst, n⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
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

theorem run_copy {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
    (entry : Entry p s base) (checked : Checked) (frame : Frame p s before)
    (linked : (offset, Callee.copy) ∈ calls)
    (atPC : before.regs.get? .PC = some (childPC base .copy))
    (toReg : before.regs.get? .x10 = some dst) (fromReg : before.regs.get? .x11 = some src)
    (lengthReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (returnReg : before.regs.get? .x1 = some (resumePC base offset))
    (stack : before.regs.get? .x2 = some (callerStack s).base)
    (width : n < 2^64) (srcFit : (⟨src, n⟩ : Region).Valid) (dstFit : (⟨dst, n⟩ : Region).Valid)
    (disjoint : (⟨src, n⟩ : Region).Disjoint ⟨dst, n⟩)
    (reads : ∀ a, (⟨src, n⟩ : Region).Contains a → Readable p s a)
    (writes : ∀ a, (⟨dst, n⟩ : Region).Contains a → (tableLoan s).Contains a) :
    ∃ trace after, Replay base (link s) before trace after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n := by
  have alignment : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame linked atPC toReg fromReg lengthReg returnReg ⟨_, stack, alignment⟩
    width srcFit dstFit disjoint reads (fun a ha => .inr (.inr (writes a ha)))
  obtain ⟨after, trace, call, done⟩ := child_terminates (base := base) checked .copy p child
  have continuation : link before = resumePC base offset := by
    simp [link, returnReg]
  rw [continuation] at done
  have nonstop : childPC base .copy ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .copy, child_code_listed base .copy, ?_⟩
    change (childPC base .copy).toNat ≤ (childPC base .copy).toNat ∧
      (childPC base .copy).toNat < (childPC base .copy).toNat + 20
    omega
  have run : Replay base (link s) before trace after := by
    have joined := Replay.child .copy offset linked atPC nonstop returnReg call done (.done after)
    simpa only [List.append_nil] using joined
  obtain ⟨copied, kept, sp, outside, metadata⟩ := copy_returns checked child call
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
    exact fun j fit => .inr (.inr (writes _ (offset_in_region dstFit fit)))
  refine ⟨trace, after, run, done, ⟨frame.copy kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩⟩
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
    exact entry.platform.backingSeparate _ _ apart (.inr (.inr (writes _ covered))) legal
      (BitVec.eq_of_toNat_eq alias.symm)


theorem run_copy_count {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
    (entry : Entry p s base) (checked : Checked) (frame : Frame p s before)
    (linked : (offset, Callee.copy) ∈ calls)
    (atPC : before.regs.get? .PC = some (childPC base .copy))
    (toReg : before.regs.get? .x10 = some dst) (fromReg : before.regs.get? .x11 = some src)
    (lengthReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (returnReg : before.regs.get? .x1 = some (resumePC base offset))
    (stack : before.regs.get? .x2 = some (callerStack s).base)
    (width : n < 2^64) (srcFit : (⟨src, n⟩ : Region).Valid) (dstFit : (⟨dst, n⟩ : Region).Valid)
    (disjoint : (⟨src, n⟩ : Region).Disjoint ⟨dst, n⟩)
    (reads : ∀ a, (⟨src, n⟩ : Region).Contains a → Readable p s a)
    (writes : ∀ a, (⟨dst, n⟩ : Region).Contains a → (tableLoan s).Contains a) :
    ∃ trace after, Replay base (link s) before trace after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n ∧ trace.length = 7 * n + 2 := by
  have alignment : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame linked atPC toReg fromReg lengthReg returnReg ⟨_, stack, alignment⟩
    width srcFit dstFit disjoint reads (fun a ha => .inr (.inr (writes a ha)))
  obtain ⟨after, trace, call, done⟩ := child_terminates (base := base) checked .copy p child
  have childLength : trace.length = 7 * n + 2 := by
    cases call with
    | copy called =>
      have size : (Discv5.Copy.RISCV64.output before).size = n := by
        simp [Discv5.Copy.RISCV64.output, Discv5.Copy.RISCV64.count, lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      have exactLen := (checked.copy.termination (copyPlacement p) (childPC base .copy) before child).2.1 after _ called
      simpa [size] using exactLen
  have continuation : link before = resumePC base offset := by
    simp [link, returnReg]
  rw [continuation] at done
  have nonstop : childPC base .copy ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .copy, child_code_listed base .copy, ?_⟩
    change (childPC base .copy).toNat ≤ (childPC base .copy).toNat ∧
      (childPC base .copy).toNat < (childPC base .copy).toNat + 20
    omega
  have run : Replay base (link s) before trace after := by
    have joined := Replay.child .copy offset linked atPC nonstop returnReg call done (.done after)
    simpa only [List.append_nil] using joined
  obtain ⟨copied, kept, sp, outside, metadata⟩ := copy_returns checked child call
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
    exact fun j fit => .inr (.inr (writes _ (offset_in_region dstFit fit)))
  refine ⟨trace, after, run, done, ⟨frame.copy kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩, childLength⟩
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
    exact entry.platform.backingSeparate _ _ apart (.inr (.inr (writes _ covered))) legal
      (BitVec.eq_of_toNat_eq alias.symm)

theorem CopyEffect.keepSpills {p : Placement} {s before after : Machine} {base src dst : Address} {n : Nat}
    (entry : Entry p s base) (copy : CopyEffect p s before after src dst n)
    (table : ∀ a, (⟨dst,n⟩ : Region).Contains a → (tableLoan s).Contains a)
    (spill : SpillIntact p s before) : SpillIntact p s after := by
  intro a inside
  have outside : ¬(⟨dst,n⟩ : Region).Contains a := fun hit =>
    entry.stackSeparate a (.inl inside) (table_within_lookup entry (table a hit))
  exact (copy.outside a outside (.inr (.inl inside))).trans (spill a inside)

end Discv5.CandidateInsert.RISCV64
