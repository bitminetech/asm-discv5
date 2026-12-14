import ImportedProofs.Discv5ENRDecode.ARM64TableRoot
import ImportedProofs.Discv5ENRDecode.ARM64Signature

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The signature on a list root comes from table row one. A missing row,
non-string row or wrong payload size leaves the stack slot untouched. -/
theorem continueSignature {base : BitVec 64} {target : Callee → BitVec 64}
    {items : Region} {rows : Array Record} {s : State}
    (pc : s.pc = base + 0xa0) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : s.readReg64 .x23 = items.base + 24)
    (count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size)
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (grants : PublishedTable s.mem items rows)
    (aligned : s.spAligned = true)
    (slot : s.mem.canWrite (s.sp + 104) 8 = true) :
    let valid := 1 < rows.size ∧ (recordAt rows 1).kind = .bytes ∧ (recordAt rows 1).length = 64
    ∃ t, Steps (program base target) s t ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.pc = base + (if valid then 0xcc else 0x494) ∧
      t.mem = (if valid then s.mem.write64 (s.sp + 104) (items.base + 56) else s.mem) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  dsimp only
  obtain ⟨a, sa, mem, sp, run, x0, idx, x23, _, site, kept⟩ := signaturePresentGate pc live loaded
  have bound : rows.size < 2 ^ 64 := layout.1.2.2.2.2.2.1
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at site
  by_cases present : 1 < rows.size
  · rw [if_neg (Nat.not_le.mpr present)] at site
    have ptr : a.readReg64 .x23 + 32#64 = items.base + 56#64 := by
      rw [x23, table, BitVec.add_assoc]
      rfl
    have endWord : a.readReg64 .x23 + 32#64 + 16#64 = items.base + 72#64 := by
      rw [ptr, BitVec.add_assoc]
      rfl
    have extent : 24 + 32 * rows.size ≤ items.bytes := layout.1.2.2.2.1
    have readKind : a.mem.canRead (a.readReg64 .x23 + 32#64) 8 = true := by
      rw [ptr, mem]
      exact published_table_read layout grants 56 8 (by omega)
    have readLength : a.mem.canRead (a.readReg64 .x23 + 32#64 + 16#64) 8 = true := by
      rw [endWord, mem]
      exact published_table_read layout grants 72 8 (by omega)
    obtain ⟨b, ab, bm, bsp, brun, bx0, tag, _, _, branch, held⟩ :=
      signatureFieldsGate site run (mem.symm ▸ loaded) idx readKind readLength
    have lookup : recordAt rows 1 = rows[1] := by
      simp [recordAt, Array.getElem?_eq_getElem present]
    obtain ⟨kindWord, _, lengthWord, _⟩ := layout.2 ⟨1, present⟩
    change WordAt s.mem.read8 items.base 56 (if rows[1].kind = .bytes then 1 else 2) at kindWord
    change WordAt s.mem.read8 items.base 72 rows[1].length at lengthWord
    rw [← lookup] at kindWord lengthWord
    have kindAt : a.mem.read64 (items.base + 56#64) =
        if (recordAt rows 1).kind = .bytes then 1#64 else 2#64 := by
      rw [mem, Rlp.Layout.read_word_at kindWord]
      cases (recordAt rows 1).kind <;> rfl
    have lengthAt : a.mem.read64 (items.base + 72#64) = BitVec.ofNat 64 (recordAt rows 1).length :=
      mem.symm ▸ Rlp.Layout.read_word_at lengthWord
    have branch' : b.pc = base +
        (if (recordAt rows 1).kind = .bytes ∧ (recordAt rows 1).length = 64 then 0xc8 else 0x494) := by
      change b.pc = base + (if a.mem.read64 (a.readReg64 .x23 + 32#64) = 1#64 ∧
        a.mem.read64 (a.readReg64 .x23 + 32#64 + 16#64) = 64#64 then 0xc8 else 0x494) at branch
      rw [endWord, ptr, kindAt, lengthAt] at branch
      have lengthEq : BitVec.ofNat 64 (recordAt rows 1).length = 64#64 ↔
          (recordAt rows 1).length = 64 := by
        constructor
        · intro h
          have eq := congrArg BitVec.toNat h
          simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (recordAt rows 1).length < 2^64
            from lengthWord.1)] using eq
        · intro h
          rw [h]
      cases hk : (recordAt rows 1).kind <;> simpa [hk, lengthEq] using branch
    have memory := bm.trans mem
    have stack := bsp.trans sp
    by_cases valid : (recordAt rows 1).kind = .bytes ∧ (recordAt rows 1).length = 64
    · rw [if_pos valid] at branch'
      have grant : b.mem.canWrite (b.sp + 104) 8 = true := by rwa [memory, stack]
      have balign : b.spAligned = true := by simpa only [State.spAligned, stack] using aligned
      obtain ⟨t, bt, pos, running, tsp, regs, write⟩ :=
        saveSignature branch' brun (memory.symm ▸ loaded) balign grant
      have t0 : t.readReg64 .x0 = s.readReg64 .x0 := by
        change t.regs.read 0 = _
        rw [regs]
        exact bx0.trans x0
      refine ⟨t, appendSteps (appendSteps sa ab) (.step bt (.refl t)), tsp.trans stack, running,
        t0, by simpa [present, valid] using pos, ?_, ?_⟩
      · have sig : b.readReg64 .x12 = items.base + 56 := tag.trans ptr
        simp only [present, true_and, if_pos valid]
        rw [write, memory, stack, sig]
      · intro r lower upper
        rw [regs]
        exact (held r lower upper).trans (kept r lower upper)
    · rw [if_neg valid] at branch'
      exact ⟨b, appendSteps sa ab, stack, brun, bx0.trans x0,
        by simpa [present, valid] using branch', by simpa [present, valid] using memory,
        fun r lower upper => (held r lower upper).trans (kept r lower upper)⟩
  · rw [if_pos (Nat.le_of_not_gt present)] at site
    exact ⟨a, sa, sp, run, x0, by simpa [present] using site, by simpa [present] using mem, kept⟩

end Discv5.ENRDecode.ARM64
