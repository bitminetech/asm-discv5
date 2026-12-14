import ImportedProofs.Discv5ENRDecode.ARM64PairOutputScan
import ImportedProofs.Discv5ENRDecode.ARM64LockedAuthentication
import ImportedProofs.Discv5ENRDecode.ARM64ParserContinuation

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem PairOutputRows.transfer {out : BitVec 64} {m n : Memory} {rows : Array Record}
    {start : Nat} {children : List Nat} {count : Nat} (visible : PairOutputRows out m rows start children count)
    (cells : ∀ i < count, ∀ q, Within (out + BitVec.ofNat 64 (136 + 24 * (start + i))) 20 q →
      n.cells q = m.cells q) : PairOutputRows out n rows start children count := by
  induction visible with
  | done => exact .done _
  | @next index key value number tail first rest ih =>
    refine .next (PairSpanWords.transfer first ?_) (ih ?_)
    · intro q hit
      apply cells 0 (by omega) q
      simpa only [Nat.add_zero] using hit
    · intro i small q hit
      apply cells (i + 1) (by omega) q
      rw [show index + (i + 1) = index + 1 + i by omega]
      exact hit

theorem ParserContinuation.outputRows {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) :
    ∃ rows, Discv5.RLPDecode.reference .enr wire = .ok rows ∧
      PairOutputRows out.base t.mem rows 0 (childIndices rows 3 rows.size) (t.readReg64 .x27).toNat := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : 0x3c8#64 ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n parsed _ cap cursor _ zeroCount _ _ _ _ scan =>
    have count : (start.readReg64 .x27).toNat = 0 := by rw [zeroCount]; rfl
    have physical := scan.outputRows loan parsed auth (by rw [count, Nat.zero_add]; exact cap)
    refine ⟨rows, parsed, ?_⟩
    rw [scan.authCount auth, count, Nat.zero_add]
    rwa [cursor, count] at physical

theorem ParserContinuation.publishedOutputByte {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) {i : Nat} (fit : i < 3208)
    (fields : ¬ FieldWrites out.base (out.base + BitVec.ofNat 64 i))
    (sequence : i < 72 ∨ 80 ≤ i)
    (slot : ∀ j < (t.readReg64 .x27).toNat,
      ¬ Within (out.base + BitVec.ofNat 64 (136 + 24 * j)) 20 (out.base + BitVec.ofNat 64 i)) :
    t.mem.cells (out.base + BitVec.ofNat 64 i) = returned.mem.cells (out.base + BitVec.ofNat 64 i) := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : 0x3c8#64 ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n parsed _ cap cursor _ zeroCount _ _ _ startMemory scan =>
    let a := out.base + BitVec.ofNat 64 i
    have inOutput : out.Contains a := Crypto.ARM64.Imported.caller_region_contains_offset _ loan.outValid _
      (by have := loan.outFit; omega)
    have count : (start.readReg64 .x27).toNat = 0 := by rw [zeroCount]; rfl
    have lastCount : (t.readReg64 .x27).toNat = n := by rw [scan.authCount auth, count, Nat.zero_add]
    have rowFrame := scan.keepsOutputByte loan auth a inOutput fields (fun j jFit => by
      rw [count, Nat.zero_add]
      exact slot j (by rwa [lastCount]))
    have sequenceAway : ∀ k < 8, a ≠ out.base + 72#64 + BitVec.ofNat 64 k := by
      intro k small h
      change out.base + BitVec.ofNat 64 i = out.base + BitVec.ofNat 64 72 + BitVec.ofNat 64 k at h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      have offset := congrArg BitVec.toNat ((BitVec.add_right_inj out.base).mp h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega : 72 + k < 2^64)] at offset
      omega
    have signatureAway : ∀ k < 8, a ≠ stack + 104#64 + BitVec.ofNat 64 k := by
      intro k small h
      apply loan.stackApart a _ inOutput
      refine ⟨8 + k, by omega, ?_⟩
      rw [h, BitVec.ofNat_add]
      simp only [← BitVec.add_assoc]
      rw [BitVec.add_assoc stack 96#64 8#64, show 96#64 + 8#64 = 104#64 by decide]
    rw [rowFrame, startMemory]
    exact (writeWord_outside _ _ _ sequenceAway).trans (writeWord_outside _ _ _ signatureAway)

theorem ParserContinuation.reservedPairByte {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) {k j : Nat} (kFit : k < 128) (reserved : 20 ≤ j) (jFit : j < 24) :
    let a := out.base + BitVec.ofNat 64 (136 + 24 * k + j)
    t.mem.cells a = returned.mem.cells a := by
  let i := 136 + 24 * k + j
  have iFit : i < 3208 := by dsimp only [i]; omega
  have byte : Within (out.base + BitVec.ofNat 64 i) 1 (out.base + BitVec.ofNat 64 i) := ⟨0, by decide, by simp⟩
  have point := publishedOutputByte loan cont auth iFit
    (pairFields_notInTail (by dsimp only [i]; omega) (by omega) byte) (.inr (by dsimp only [i]; omega))
  apply point
  intro h hFit
  have count := cont.authenticationPairCount loan auth
  by_cases lt : h ≤ k
  · intro inSlot
    exact differentSlices (by dsimp only [i]; omega) (by omega) inSlot byte
  · exact differentSlices (by dsimp only [i]; omega) (by omega) byte

theorem ParserContinuation.unusedPairByte {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) {i : Nat} (lo : 136 + 24 * (t.readReg64 .x27).toNat ≤ i) (hi : i < 3208) :
    t.mem.cells (out.base + BitVec.ofNat 64 i) = returned.mem.cells (out.base + BitVec.ofNat 64 i) := by
  have byte : Within (out.base + BitVec.ofNat 64 i) 1 (out.base + BitVec.ofNat 64 i) := ⟨0, by decide, by simp⟩
  apply publishedOutputByte loan cont auth hi (pairFields_notInTail (by omega) (by omega) byte) (.inr (by omega))
  intro j small hit
  exact differentSlices (by omega) (by omega) hit byte

end Discv5.ENRDecode.ARM64
