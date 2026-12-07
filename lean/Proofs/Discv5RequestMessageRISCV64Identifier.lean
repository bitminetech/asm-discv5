import Proofs.Discv5RequestMessageRISCV64Prefix
import Proofs.Discv5RequestMessageRISCV64CalleeAccess

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096

theorem identifier_call {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (preludeState : PrefixResult p initial base s)
    (checked : Equal StoreBE.RISCV64.requirements) :
    ∃ child t trace, CallerReplay base (link initial) s [callEvent base 24] child ∧
      StoreBE.RISCV64.Call (storeTarget base) child t trace ∧ Cursor p initial base 25 t ∧
      t.regs.get? .x26 = some (scratch initial) ∧ t.regs.get? .x9 = some (request initial) ∧
      t.regs.get? .x18 = some (source initial) ∧ trace.length = 51 ∧
      (view p t).byteAt (source initial) = 136#8 ∧
      (∀ i : Fin 8, (view p t).byteAt (source initial + 1#64 + BitVec.ofNat 64 i.val) =
        (StoreBE.ethlibEncode (requestIdValue p initial) 8)[i.val]'(by simp [i.isLt])) ∧
      trace = StoreBE.RISCV64.publicTrace (storeTarget base) (source initial + 1#64) 8 ∧
      TraceGranted p initial base ((StoreBE.RISCV64.publicTrace (storeTarget base) (source initial + 1#64) 8).map storeAccess) := by
  let child := childState base 24 s (storeTarget base) (base + 62#64)
  have targetAligned : Sail.BitVec.access (storeTarget base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    unfold storeTarget
    rw [BitVec.toNat_sub_of_le (by change 9232 ≤ base.toNat; have := entry.calleesBelow; omega)]
    change (base.toNat - 9232) % 2 = 0
    have := entry.alignment
    have := entry.calleesBelow
    omega
  have native := direct_call entry preludeState.cursor.frame preludeState.cursor.pc (-9290) (i := 24)
    rfl (store_call_target base) (resume := base + 62#64)
    (by change base + 58#64 + 4#64 = base + 62#64; rw [BitVec.add_assoc]; rfl) targetAligned
  have frame : Frame p initial child := child_frame (i := 24) preludeState.cursor.frame
  have a0 : child.regs.get? .x10 = some (source initial + 1#64) := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, preludeState.destinationReg]
  have a1 : child.regs.get? .x11 = some (requestIdValue p initial) := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, preludeState.idReg]
  have a2 : child.regs.get? .x12 = some 8 := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, preludeState.countReg]
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, childState, prepared, read_put_other, preludeState.cursor.stack]
  have ra : child.regs.get? .x1 = some (base + 62#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ptrEq : StoreBE.RISCV64.pointer child = source initial + 1#64 := by
    change (child.regs.get? .x10).getD 0 = _
    rw [a0]
    rfl
  have valueEq : StoreBE.RISCV64.inputValue child = requestIdValue p initial := by
    change (child.regs.get? .x11).getD 0 = _
    rw [a1]
    rfl
  have countEq : StoreBE.RISCV64.count child = 8 := by
    change (child.regs.get? .x12).getD 0 = _
    rw [a2]
    rfl
  have raEq : StoreBE.RISCV64.link child = base + 62#64 := by
    change (child.regs.get? .x1).getD 0 = _
    rw [ra]
    rfl
  have lengthEq : (StoreBE.RISCV64.output child).size = 8 := by
    change (StoreBE.RISCV64.count child).toNat = 8
    rw [countEq]
    rfl
  have tempSpan : Span (temporary initial) (source initial + 1#64) 8 :=
    regionSpan (temporary_valid entry) (offset := 1) (width := 8) (by change 9 ≤ 37; decide)
  have outFits : (StoreBE.RISCV64.output child).Valid := by
    have temp := temporary_valid entry
    change (source initial).toNat + 37 ≤ 2^64 at temp
    change (StoreBE.RISCV64.pointer child).toNat + (StoreBE.RISCV64.output child).size ≤ 2^64
    rw [ptrEq, lengthEq, BitVec.toNat_add, show (1#64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have restricted (addr : Address) (inside : (StoreBE.RISCV64.output child).Contains addr) :
      (temporary initial).Contains addr := by
    obtain ⟨i, fit, eq⟩ := contains_index inside
    rw [lengthEq] at fit
    change addr = StoreBE.RISCV64.pointer child + BitVec.ofNat 64 i at eq
    rw [eq, ptrEq]
    exact tempSpan i fit
  have retInside : (callerCode base).Contains (base + 62#64) := by
    have fits := body_span (off := 62) (width := 1) (entry.codeValid (callerCode base) (by simp [code])) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fits 0 (by decide)
  have retAligned : Sail.BitVec.access (base + 62#64) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    apply aligned_add (n := 62) _ (by decide) (by decide)
    have := entry.alignment
    omega
  have started := store_entry entry frame (read_put _ _ _) sp (ptrEq.symm ▸ a0)
    (valueEq.symm ▸ a1) (countEq.symm ▸ a2) (raEq.symm ▸ ra) (lengthEq ▸ Nat.le_refl 8)
    outFits restricted (raEq.symm ▸ retAligned) (raEq.symm ▸ retInside)
  obtain ⟨t, trace, call, endFrame, kept, retiredCount, bytes, outsideTemp⟩ :=
    store_checked checked frame started restricted
  have endSp := (kept.protectedRegisters .x2 rfl).trans sp
  have endPc := call.returns.trans (congrArg some raEq)
  have saved : StackCells p initial t := by
    intro address inside
    apply Eq.trans (outsideTemp (p.physical address) _)
    · exact preludeState.cursor.memory address inside
    · rintro ⟨addr, tempLoan, eq⟩
      have same := entry.platform.ownedDistinct address addr ⟨stack initial, by simp [owned], inside⟩
        ⟨temporary initial, by simp [owned], tempLoan⟩ eq
      exact (List.pairwise_cons.mp entry.ownedApart).1 (temporary initial) (by simp) address inside (same ▸ tempLoan)
  have preserves (reg : Register) (noWrite : StoreBE.RISCV64.WritableRegister reg = false)
      (pc : reg ≠ .PC) (npc : reg ≠ .nextPC) (linkReg : reg ≠ .x1) :
      t.regs.get? reg = s.regs.get? reg := by
    rw [kept.protectedRegisters reg noWrite]
    unfold child childState prepared
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ linkReg,
      read_put_other _ _ _ _ npc, read_put_other _ _ _ _ npc]
  obtain ⟨_, _, outsideOutput, _⟩ :=
    checked.memorySafety (storeLayout p) (storeTarget base) child t trace started call
  have tagOutside : ¬StoreBE.RISCV64.outputBacking (storeLayout p) child (p.physical (source initial)).toNat := by
    rintro ⟨i, fit, backing⟩
    rw [lengthEq] at fit
    have tempAt := tempSpan i fit
    have tempStart : (temporary initial).Contains (source initial) := by
      have startSpan := regionSpan (temporary_valid entry) (offset := 0) (width := 1) (by change 1 ≤ 37; decide)
      simpa only [temporary, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using startSpan 0 (by decide)
    change (p.physical (source initial)).toNat =
      (p.physical (StoreBE.RISCV64.pointer child + BitVec.ofNat 64 i)).toNat at backing
    rw [ptrEq] at backing
    have virtual := entry.platform.ownedDistinct _ _
      ⟨temporary initial, by simp [owned], tempStart⟩ ⟨temporary initial, by simp [owned], tempAt⟩
      (BitVec.eq_of_toNat_eq backing)
    rw [BitVec.add_assoc] at virtual
    have index : 0#64 = 1#64 + BitVec.ofNat 64 i := by
      apply (BitVec.add_right_inj (source initial)).mp
      rw [BitVec.add_zero]
      exact virtual
    have iFit : i < 2^64 := by omega
    have impossible := congrArg BitVec.toNat index
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit,
      show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] at impossible
    rw [Nat.mod_eq_of_lt (show 1 + i < 2^64 by omega)] at impossible
    omega
  have tagSame := outsideOutput _ tagOutside
  refine ⟨child, t, trace, native, call, ⟨endFrame, endPc, endSp, saved⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (preserves .x26 rfl (by decide) (by decide) (by decide)).trans preludeState.scratchReg
  · exact (preserves .x9 rfl (by decide) (by decide) (by decide)).trans preludeState.requestReg
  · exact (preserves .x18 rfl (by decide) (by decide) (by decide)).trans preludeState.payloadReg
  · rw [retiredCount, lengthEq]
  · change (t.mem[(p.physical (source initial)).toNat]?).getD 0 = _
    rw [tagSame]
    exact preludeState.stringTag
  · intro i
    let j : Fin (StoreBE.RISCV64.output child).size := ⟨i.val, lengthEq.symm ▸ i.isLt⟩
    simpa only [j, ptrEq, valueEq, lengthEq] using bytes j
  · simpa only [ptrEq, lengthEq] using store_trace_exact started call
  · have eq := store_trace_exact started call
    rw [ptrEq, lengthEq] at eq
    rw [← eq]
    exact store_accesses_granted entry checked started call restricted

end Discv5.RequestMessage.RISCV64
