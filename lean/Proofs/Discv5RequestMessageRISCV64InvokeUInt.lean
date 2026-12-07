import Proofs.Discv5RequestMessageRISCV64Control
import Proofs.Discv5RequestMessageRISCV64StableData
import Proofs.Discv5RequestMessageRISCV64CalleeAccess
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096

private theorem output_memory_congr (layout : StoreBE.RISCV64.Placement) {a b : Machine}
    (address : Address) (bytes : List (BitVec 8)) (same : a.mem = b.mem) :
    (StoreBE.RISCV64.outputMemory layout a address bytes).mem =
      (StoreBE.RISCV64.outputMemory layout b address bytes).mem := by
  induction bytes generalizing a b address with
  | nil => exact same
  | cons byte rest ih =>
    apply ih
    change a.mem.insert _ _ = b.mem.insert _ _
    rw [same]

theorem invoke_uint {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 71}
    (entry : Entry p initial base) (cursor : Cursor p initial base i s)
    (checked : Equal RLPUInt.RISCV64.requirements) (offset : Nat) (value : Address)
    (fit : offset + (RLPUInt.ethlibReference value).length ≤ 37)
    (ptrReg : s.regs.get? .x10 = some (source initial + BitVec.ofNat 64 offset))
    (valReg : s.regs.get? .x11 = some value)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (target : sitePC base i + imm.signExtend 64 = uintTarget base) :
    let bytes := RLPUInt.ethlibReference value
    let ptr := source initial + BitVec.ofNat 64 offset
    ∃ child t trace, CallerReplay base (link initial) s [callEvent base i] child ∧
      RLPUInt.RISCV64.Completed (storeLayout p) (uintTarget base) child t trace ∧
      Cursor p initial base j t ∧ trace.length ≤ 74 ∧
      t.regs.get? .x10 = some (ptr + BitVec.ofNat 64 bytes.length) ∧
      t.mem = (StoreBE.RISCV64.outputMemory (storeLayout p) s ptr bytes).mem ∧
      (∀ r, RLPUInt.RISCV64.WritableRegister r = false → r ≠ .x1 →
        t.regs.get? r = s.regs.get? r) ∧
      trace = uintTrace (uintTarget base) ptr value ∧
      TraceGranted p initial base ((uintTrace (uintTarget base) ptr value).map uintAccess) := by
  intro bytes ptr
  let child := childState base i s (uintTarget base) (sitePC base j)
  have targetAligned : Sail.BitVec.access (uintTarget base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    unfold uintTarget
    rw [BitVec.toNat_sub_of_le (by change 9008 ≤ base.toNat; have := entry.calleesBelow; omega)]
    change (base.toNat - 9008) % 2 = 0
    have := entry.alignment
    have := entry.calleesBelow
    omega
  have edge : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have native := direct_call entry cursor.frame cursor.pc imm op target edge targetAligned
  have frame : Frame p initial child := child_frame cursor.frame
  have a0 : child.regs.get? .x10 = some ptr := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, ptrReg]
    rfl
  have a1 : child.regs.get? .x11 = some value := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, valReg]
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, cursor.stack]
  have ra : child.regs.get? .x1 = some (sitePC base j) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ptrEq : RLPUInt.RISCV64.pointer child = ptr := by
    change (child.regs.get? .x10).getD 0 = _
    rw [a0]
    rfl
  have valueEq : RLPUInt.RISCV64.inputValue child = value := by
    change (child.regs.get? .x11).getD 0 = _
    rw [a1]
    rfl
  have linkEq : RLPUInt.RISCV64.link child = sitePC base j := by
    change (child.regs.get? .x1).getD 0 = _
    rw [ra]
    rfl
  have lengthEq : (RLPUInt.RISCV64.output child).size = bytes.length := by
    change (RLPUInt.reference (RLPUInt.RISCV64.inputValue child)).length = _
    rw [valueEq, ← RLPUInt.ethlibReference_eq]
  have tempSpan : Span (temporary initial) ptr bytes.length :=
    regionSpan (temporary_valid entry) fit
  change offset + bytes.length ≤ 37 at fit
  have outFits : (RLPUInt.RISCV64.output child).base.toNat + (RLPUInt.RISCV64.output child).size < 2^64 := by
    have temp := entry.scratchBound
    change (scratch initial).toNat + 11016 + 37 < 2^64 at temp
    have sourceNat : (source initial).toNat = (scratch initial).toNat + 11016 := by
      change (scratch initial + 11016#64).toNat = _
      rw [BitVec.toNat_add, show (11016#64).toNat = 11016 from rfl, Nat.mod_eq_of_lt (by omega)]
    change (RLPUInt.RISCV64.pointer child).toNat + (RLPUInt.RISCV64.output child).size < 2^64
    rw [ptrEq, lengthEq]
    change (source initial + BitVec.ofNat 64 offset).toNat + bytes.length < 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
      sourceNat, Nat.mod_eq_of_lt (show (scratch initial).toNat + 11016 + offset < 2^64 by omega)]
    omega
  have restricted (addr : Address) (inside : (RLPUInt.RISCV64.output child).Contains addr) :
      (temporary initial).Contains addr := by
    obtain ⟨k, bound, eq⟩ := contains_index inside
    rw [lengthEq] at bound
    change addr = RLPUInt.RISCV64.pointer child + BitVec.ofNat 64 k at eq
    rw [eq, ptrEq]
    exact tempSpan k bound
  have returnInside : (callerCode base).Contains (sitePC base j) := by
    have fits := body_span (off := (siteAt j).offset) (width := 1)
      (entry.codeValid (callerCode base) (by simp [code])) (by have h := (geometry (site_mem j)).2.1; change (siteAt j).offset + 2 ≤ 182 at h; omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fits 0 (by decide)
  have returnAlign : (sitePC base j).toNat % 2 = 0 := by
    unfold sitePC
    apply aligned_add _ (geometry (site_mem j)).1 (by decide)
    have := entry.alignment
    omega
  have started := uint_entry entry frame (read_put _ _ _) sp (ptrEq.symm ▸ a0) (valueEq.symm ▸ a1)
    (linkEq.symm ▸ ra) outFits restricted (linkEq.symm ▸ returnAlign) (linkEq.symm ▸ returnInside)
  obtain ⟨t, trace, call, endFrame, kept, count, memory, pointer, outside⟩ := uint_checked checked frame started restricted
  have saved : StackCells p initial t := by
    intro address inside
    apply Eq.trans (outside (p.physical address) _)
    · exact cursor.memory address inside
    · rintro ⟨addr, hit, eq⟩
      have temp := restricted addr hit
      have same := entry.platform.ownedDistinct address addr ⟨stack initial, by simp [owned], inside⟩
        ⟨temporary initial, by simp [owned], temp⟩ eq
      exact (List.pairwise_cons.mp entry.ownedApart).1 (temporary initial) (by simp) address inside (same ▸ temp)
  refine ⟨child, t, trace, native, call,
    ⟨endFrame, call.2.1.trans (congrArg some linkEq), (kept.protectedRegisters .x2 rfl).trans sp, saved⟩,
    count, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ptrEq, valueEq] using pointer
  · rw [memory, ptrEq, valueEq]
    exact output_memory_congr (storeLayout p) (a := child) (b := s) ptr bytes rfl
  · intro r unchanged noLink
    have noPC : r ≠ .PC := by intro eq; subst r; contradiction
    have noNext : r ≠ .nextPC := by intro eq; subst r; contradiction
    rw [kept.protectedRegisters r unchanged]
    unfold child childState prepared
    rw [read_put_other _ _ _ _ noPC, read_put_other _ _ _ _ noLink,
      read_put_other _ _ _ _ noNext, read_put_other _ _ _ _ noNext]
  · simpa only [ptrEq, valueEq] using uint_trace_exact checked started call
  · have eq := uint_trace_exact checked started call
    rw [ptrEq, valueEq] at eq
    rw [← eq]
    exact uint_accesses_granted entry checked started call restricted

end Discv5.RequestMessage.RISCV64
