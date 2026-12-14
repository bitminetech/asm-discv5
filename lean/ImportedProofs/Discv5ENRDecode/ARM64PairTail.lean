import ImportedProofs.Discv5ENRDecode.ARM64ParserPublishedOutput

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Zero.ARM64 (Within)
open Rlp.Reference

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

theorem reference_checked_record {capacity : Nat} {wire : ByteArray} {checked : CheckedRecord}
    (success : reference capacity wire = .checked checked) :
    EthLib.Networking.Enr.decode wire = .ok checked.record := by
  unfold reference referenceUsing at success
  split at success
  · contradiction
  next enough =>
    cases decoded : EthLib.Networking.Enr.decode wire with
    | error error => simp only [decoded, Except.toOption, Option.bind] at success; contradiction
    | ok record =>
      simp only [decoded, Except.toOption, Option.bind] at success
      cases built : checkV4 record with
      | none => rw [built] at success; contradiction
      | some result =>
        rw [built] at success
        cases success
        exact congrArg Except.ok (checkV4Using_checked built).1.symm

theorem AuthenticationIsolation.keepsOutputRange {encoded table out : Crypto.Baseline.Region}
    {s : State} (isolation : AuthenticationIsolation encoded table out s) (output : s.readReg64 .x21 = out.base)
    (valid : out.Valid) (width : 3208 ≤ out.bytes) {i : Nat} (lo : 32 ≤ i) (hi : i < 3208)
    (countApart : i < 128 ∨ 136 ≤ i) :
    ¬ AuthenticationWrites s (out.base + BitVec.ofNat 64 i) := by
  let a := out.base + BitVec.ofNat 64 i
  have inside : out.Contains a := caller_region_contains_offset _ valid _ (by omega)
  have one : Within (out.base + BitVec.ofNat 64 i) 1 a := ⟨0, by decide, by simp [a]⟩
  rintro (nested | scratch | digest | count)
  · exact isolation.outputBelow a inside nested
  · exact isolation.outputScratch a inside scratch
  · rw [output] at digest
    have digestAt : Within (out.base + BitVec.ofNat 64 0) 32 a := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using digest
    exact differentSlices (by omega) (by omega) digestAt one
  · rw [output, show 128#64 = BitVec.ofNat 64 128 from rfl] at count
    rcases countApart with before | after
    · exact differentSlices (by omega) (by omega) one count
    · exact differentSlices (by omega) (by omega) count one

theorem AuthenticationIsolation.keepsOutputTail {encoded table out : Crypto.Baseline.Region}
    {s : State} (isolation : AuthenticationIsolation encoded table out s) (output : s.readReg64 .x21 = out.base)
    (valid : out.Valid) (width : 3208 ≤ out.bytes) {i : Nat} (lo : 136 ≤ i) (hi : i < 3208) :
    ¬ AuthenticationWrites s (out.base + BitVec.ofNat 64 i) :=
  isolation.keepsOutputRange output valid width (by omega) hi (.inr lo)

structure PublishedPairTail (base : BitVec 64) (m : Memory) (rows : Array Record) (count : Nat) : Prop where
  spans : PairOutputRows base m rows 0 (childIndices rows 3 rows.size) count
  reserved : ∀ k < 128, ∀ j, 20 ≤ j → j < 24 → m.read8 (base + BitVec.ofNat 64 (136 + 24 * k + j)) = 0#8
  unused : ∀ i, 136 + 24 * count ≤ i → i < 3208 → m.read8 (base + BitVec.ofNat 64 i) = 0#8

theorem ParserContinuation.completedPairTail {base target encoded table out stack off wire returned s} {final : State}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (authPC : s.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (isolation : AuthenticationIsolation encoded table out s)
    (zero : ∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    (frame : ∀ a, ¬ AuthenticationWrites s a → final.mem.cells a = s.mem.cells a)
    {capacity : Nat} {checked : CheckedRecord} (success : reference capacity wire = .checked checked) :
    ∃ rows, Discv5.RLPDecode.reference .enr wire = .ok rows ∧
      PublishedPairTail out.base final.mem rows checked.record.pairs.length := by
  obtain ⟨record, tableRows, parsed, _, _, _, count, _, _, _, decode⟩ := cont.lockedRecord loan authPC bounded
  obtain ⟨rows, decodedRows, physical⟩ := cont.outputRows loan authPC
  obtain ⟨_, _, _, _, auth⟩ := cont.authentication loan authPC
  have bound := cont.authenticationPairCount loan authPC
  have same : checked.record = record := by
    have h := reference_checked_record success
    rw [decode] at h
    split at h
    · exact Except.ok.inj h.symm
    · contradiction
  have n : checked.record.pairs.length = (s.readReg64 .x27).toNat := same ▸ count
  refine ⟨rows, decodedRows, ⟨?_, ?_, ?_⟩⟩
  · rw [n]
    apply physical.transfer
    intro i small q atSlot
    obtain ⟨j, jFit, address⟩ := atSlot
    rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add] at address
    rw [address]
    exact frame _ (isolation.keepsOutputTail auth.outReg loan.outValid loan.outFit (i := 136 + 24 * i + j) (by omega) (by omega))
  · intro k small j lo hi
    have keep := cont.reservedPairByte loan authPC small lo hi
    simp only [Memory.read8, frame _ (isolation.keepsOutputTail auth.outReg loan.outValid loan.outFit
      (by omega : 136 ≤ 136 + 24 * k + j) (by omega : 136 + 24 * k + j < 3208)), keep]
    exact zero _ (by omega)
  · intro i lo hi
    have low : 136 ≤ i := by omega
    rw [n] at lo
    have keep := cont.unusedPairByte loan authPC lo hi
    simp only [Memory.read8, frame _ (isolation.keepsOutputTail auth.outReg loan.outValid loan.outFit low hi), keep]
    exact zero _ hi

end Discv5.ENRDecode.ARM64
