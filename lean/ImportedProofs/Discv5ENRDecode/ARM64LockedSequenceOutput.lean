import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationFrames

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Rlp.Reference
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem pairKeepsFixedOutput {base target encoded table out stack off wire rows s prepared t a}
    (loan : PairLoan base target encoded table out stack)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (present : pairValuePresent s) (setup : PairValueSetup s prepared)
    (continued : PairContinueResult base prepared t)
    (fixed : Within out.base 136 a) (outside : ¬ FieldWrites out.base a) :
    t.mem.cells a = s.mem.cells a := by
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have output := (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have slotApart : ¬ Within (prepared.readReg64 .x17) 24 a := by
    have fit := Nat.le_trans (pairSlotOffset_fits present) (by decide : 3208 ≤ 2^64)
    have after : 0 + 136 ≤ pairSlotOffset s := by unfold pairSlotOffset; omega
    rw [slot]
    apply differentSlices (a := 0) after fit
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fixed
  have keepSlot := (pairSlotMemory_frame base prepared).1 a slotApart
  have keepSaved : prepared.mem.cells a = s.mem.cells a := by
    rw [setup.memory, inv.sp]
    apply writeWord_outside
    intro j hi same
    have belongs : out.Contains a := by
      rw [← BitVec.add_zero out.base] at fixed
      exact sliceInRegion loan.outValid (off := 0) (Nat.le_trans (by decide) loan.outFit) fixed
    exact loan.stackApart a ⟨j, by omega, same⟩ belongs
  rw [continued.memory, pairContinuedMemory]
  split
  · have writes := stringFieldWriteFrame (pairDispatchState base prepared)
    change FieldWriteFrame (prepared.readReg64 .x21) (pairSlotMemory base prepared)
      (stringFieldMemory (pairDispatchState base prepared)) at writes
    rw [output] at writes
    exact (writes.1 a outside).trans (keepSlot.trans keepSaved)
  · exact keepSlot.trans keepSaved

theorem PairScanResult.keepsFixedOutput {base target encoded table out stack off wire rows s t n a}
    (loan : PairLoan base target encoded table out stack)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (fixed : Within out.base 136 a) (outside : ¬ FieldWrites out.base a) :
    t.mem.cells a = s.mem.cells a := by
  have outHit : out.Contains a := by
    rw [← BitVec.add_zero out.base] at fixed
    exact sliceInRegion loan.outValid (off := 0) (Nat.le_trans (by decide) loan.outFit) fixed
  induction run with
  | stop inv iteration _ =>
    cases iteration with
    | exhausted _ _ gate => rw [gate]; rfl
    | keyRejected _ _ _ _ memory _ _ _ => rw [memory]
    | valueMissing _ _ _ _ _ memory _ _ _ =>
      rw [memory, inv.sp]
      exact writeWord_outside _ _ _ (fun j hi same => loan.stackApart a ⟨j, by omega, same⟩ outHit)
    | valueProcessed _ _ _ _ present setup effects =>
      exact pairKeepsFixedOutput loan inv present setup effects fixed outside
  | next inv advance _ ih =>
    exact ih.trans (pairKeepsFixedOutput loan inv advance.2.2.1 advance.2.2.2.1
      advance.2.2.2.2.1 fixed outside)

theorem ParserContinuation.sequenceOutput {base target encoded table out stack off wire returned s}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (pc : s.pc = base + 0x3c8) :
    ∃ rows, Discv5.RLPDecode.reference .enr wire = .ok rows ∧
      s.mem.read64 (out.base + 72#64) = BitVec.ofNat 64 (tableSequenceNumber wire rows) := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : (0x3c8#64) ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  cases cont with
  | malformed _ _ reject => exact (excludes (pc.symm.trans reject)).elim
  | «prefix» _ _ _ reject => exact (excludes (pc.symm.trans reject)).elim
  | pairs rows start n parsed _ _ _ _ _ _ _ _ mem scan =>
    refine ⟨rows, parsed, ?_⟩
    have same : s.mem.read64 (out.base + 72#64) = start.mem.read64 (out.base + 72#64) := by
      apply read64_same
      intro i hi
      apply scan.keepsFixedOutput loan
      · refine ⟨72 + i, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      · rintro ⟨j, hit, eq⟩
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add] at eq
        have equal := (BitVec.add_right_inj out.base).mp eq
        have numeric := congrArg BitVec.toNat equal
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 72 + i < 2^64),
          Nat.mod_eq_of_lt (by rcases hit with h | h <;> omega : j < 2^64)] at numeric
        rcases hit with h | h <;> omega
    rw [same, mem, Discv5.Bucket.ARM64.read64_write64]


theorem finishedPublishedNumbers {out : Region} {s final : State}
    (valid : out.Valid) (fits : 136 ≤ out.bytes)
    {seq count : Nat} (sequence : s.mem.read64 (out.base + 72#64) = BitVec.ofNat 64 seq)
    (pairs : (s.readReg64 .x27).toNat = count)
    (written : ∀ a, out.Contains a → ¬ Within out.base 32 a → final.mem.cells a =
      (s.mem.write64 (out.base + 128#64) (s.readReg64 .x27)).cells a) :
    final.mem.read64 (out.base + 72#64) = BitVec.ofNat 64 seq ∧
      final.mem.read64 (out.base + 128#64) = BitVec.ofNat 64 count := by
  have same (off : Nat) (lo : 32 ≤ off) (hi : off + 8 ≤ 136) :
      final.mem.read64 (out.base + BitVec.ofNat 64 off) =
        (s.mem.write64 (out.base + 128#64) (s.readReg64 .x27)).read64 (out.base + BitVec.ofNat 64 off) := by
    apply read64_same
    intro i bound
    have here : Within (out.base + BitVec.ofNat 64 off) 8 (out.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      ⟨i, bound, rfl⟩
    apply written _
      (sliceInRegion valid (off := off) (Nat.le_trans hi fits) here)
    intro hit
    have initial : Within (out.base + BitVec.ofNat 64 0) 32 (out.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
    exact differentSlices (a := 0) (b := off) lo (by omega) initial here
  constructor
  · rw [same 72 (by decide) (by decide), ← sequence]
    apply read64_same
    intro i hi
    apply writeWord_outside
    intro j hj same
    exact differentSlices (a := 72) (b := 128) (m := 8) (by decide) (by decide)
      ⟨i, hi, rfl⟩ ⟨j, hj, same⟩
  · rw [same 128 (by decide) (by decide), Discv5.Bucket.ARM64.read64_write64, ← pairs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Discv5.ENRDecode.ARM64
