import ImportedProofs.Discv5ENRDecode.ARM64PairContinueAccess
import ImportedProofs.Discv5ENRDecode.ARM64PairScan
import ImportedProofs.Discv5ENRDecode.ARM64WriteCoverage

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

structure PairInvariant (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray)
    (rows : Array Record) (s : State) : Prop where
  memory : PairMemory base target encoded table out stack off wire rows s.mem
  status : s.status = .Running
  code : s.readReg64 .x0 = 4
  sp : s.sp = stack
  aligned : s.sp.toNat % 16 = 0
  atTable : s.readReg64 .x23 = table.base + 24
  atWire : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off
  output : s.readReg64 .x21 = out.base
  count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size
  previousRead : s.readReg64 .x26 ≠ 0#64 → s.mem.canRead (s.sp + 96#64) 8 = true
  previous : PreviousWireKey s (s.readReg64 .x22) wire.size

private theorem PairInvariant.current {base target encoded table out stack off wire rows s}
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (active : (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat) :
    (s.readReg64 .x25).toNat < rows.size := by
  have bound : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
  rwa [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at active

theorem pairIterationAccess_ofInvariant {base target encoded table out stack off wire rows s}
    (loan : PairLoan base target encoded table out stack)
    (within : RowsWithin wire rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s) :
    PairIterationAccess base target s := by
  have savedWrite : s.mem.canWrite (s.sp + 96#64) 8 = true := inv.sp.symm ▸ inv.memory.savedWrite
  have aligned := Discv5.Bucket.ARM64.sp_aligned inv.aligned
  refine ⟨?_, aligned, savedWrite, ?_, ?_⟩
  · intro active
    have keys := pairKeyAccess_ofTable inv.memory.input inv.memory.items inv.memory.wireRead
      inv.memory.tableRead inv.atTable inv.atWire aligned inv.previousRead inv.previous within
      (inv.current active)
    exact ⟨keys.aligned, keys.kind, keys.offset, keys.width, keys.previousWidth, keys.previousKey, keys.currentKey⟩
  · intro i hi j hj h
    exact loan.codeStack i hi ⟨j, by omega, by rw [← inv.sp]; exact h⟩
  · intro active present t setup
    have current := inv.current active
    have valueIndex := pairValueIndex_ofTable inv.memory.items inv.count current present
    have key := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead
      inv.atTable within current
    have writeEffect : PairMemoryEffect out stack s.mem t.mem := by
      rw [setup.memory, inv.sp]
      exact PairMemoryEffect.saveWidth
    have prepared := pairMemory_after loan inv.memory writeEffect
    have atValue : t.readReg64 .x12 = pairNextValueRow t := by
      rw [setup.row, pairNextValueRow, pairNextValueRow, pairNextValueIndex, pairNextValueIndex,
        show t.readReg64 .x23 = s.readReg64 .x23 from setup.regs 23#5 (by decide) (by decide),
        show t.readReg64 .x25 = s.readReg64 .x25 from setup.regs 25#5 (by decide) (by decide)]
    have output : t.readReg64 .x21 = out.base :=
      (setup.regs 21#5 (by decide) (by decide)).trans inv.output
    have atWire : t.readReg64 .x22 = s.readReg64 .x22 := setup.regs 22#5 (by decide) (by decide)
    have nativeSlot : t.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
      rw [setup.output, pairOutputAddress_eq, inv.output]
    have aligned : t.sp.toNat % 16 = 0 := by
      rw [setup.stack]
      exact inv.aligned
    exact pairContinueAccess_ofLoans loan prepared within
      ((setup.regs 23#5 (by decide) (by decide)).trans inv.atTable) (atWire.trans inv.atWire)
      output nativeSlot (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) atValue
      (by rw [show t.readReg64 .x25 = s.readReg64 .x25 from setup.regs 25#5 (by decide) (by decide)]; exact valueIndex)
      (by rw [setup.key, atWire]; exact key.2.1)
      (by rw [setup.width]; exact key.2.2) key.1 aligned

theorem pairInvariant_afterAdvance {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (within : RowsWithin wire rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advanced : PairCursorAdvanced base s prepared t) :
    let key := recordAt rows (s.readReg64 .x25).toNat
    PairInvariant base target encoded table out stack off wire rows t ∧
      t.readReg64 .x26 = t.readReg64 .x22 + BitVec.ofNat 64 key.offset ∧
      (t.mem.read64 (t.sp + 96#64)).toNat = key.length := by
  obtain ⟨active, _, present, setup, result, _⟩ := advanced
  have pOut : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have pSlot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have writeEffect : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have continueEffect : PairMemoryEffect out stack prepared.mem t.mem := by
    rw [result.memory]
    exact PairMemoryEffect.continued loan.outValid (Nat.le_trans (pairSlotOffset_fits present) loan.outFit)
      (Nat.le_trans (by decide) loan.outFit) pSlot pOut
  have memory := pairMemory_after loan inv.memory (writeEffect.trans continueEffect)
  have sp : t.sp = s.sp := result.stack.trans setup.stack
  have wireReg : t.readReg64 .x22 = s.readReg64 .x22 :=
    (result.regs 22#5 (by decide) (by decide) (by decide)).trans
      (setup.regs 22#5 (by decide) (by decide))
  let row := recordAt rows (s.readReg64 .x25).toNat
  have current := inv.current active
  have rowEq : row = rows[(s.readReg64 .x25).toNat] := by
    simp only [row, recordAt, Array.getElem?_eq_getElem current, Option.getD_some]
  have key := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead
    inv.atTable within current
  rw [← rowEq] at key
  have keyAddr : t.readReg64 .x26 = t.readReg64 .x22 + BitVec.ofNat 64 row.offset :=
    (result.regs 26#5 (by decide) (by decide) (by decide)).trans
      (setup.previous.trans (key.2.1.trans (congrArg (· + _) wireReg.symm)))
  have keyWidth : (t.mem.read64 (t.sp + 96#64)).toNat = row.length := by
    have stackSlot : ∀ j < 8,
        t.mem.cells (t.sp + 96#64 + BitVec.ofNat 64 j) =
          prepared.mem.cells (t.sp + 96#64 + BitVec.ofNat 64 j) := by
      intro j hj
      have frame := (pairContinuedMemory_frame base prepared).1
      have outside : ¬ out.Contains (t.sp + 96#64 + BitVec.ofNat 64 j) := by
        rw [sp, inv.sp]
        exact loan.stackApart _ ⟨j, by omega, rfl⟩
      rw [result.memory]
      apply frame
      · rw [pSlot]
        exact fun h => outside (sliceInRegion loan.outValid
          (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) h)
      · rw [pOut, ← BitVec.add_zero out.base]
        exact fun h => outside (sliceInRegion loan.outValid (off := 0) (n := 136)
          (Nat.le_trans (by decide) loan.outFit) h)
    change (t.mem.read64 (t.sp + 96#64)).toNat = _
    rw [Discv5.ENREndpoint.ARM64.read64_same _ stackSlot, sp, setup.memory,
      Discv5.Bucket.ARM64.read64_write64]
    exact key.2.2
  refine ⟨?_, keyAddr, keyWidth⟩
  refine ⟨memory, result.status, result.code, sp.trans inv.sp, sp.symm ▸ inv.aligned,
    (result.regs 23#5 (by decide) (by decide) (by decide)).trans
      ((setup.regs 23#5 (by decide) (by decide)).trans inv.atTable),
    wireReg.trans inv.atWire, (result.regs 21#5 (by decide) (by decide) (by decide)).trans pOut,
    (result.regs 24#5 (by decide) (by decide) (by decide)).trans
      ((setup.regs 24#5 (by decide) (by decide)).trans inv.count), ?_, ?_⟩
  · intro _
    rw [sp]
    apply continueEffect.read
    rw [setup.memory, inv.sp]
    exact writtenWord_readable inv.memory.savedPerm
  exact ⟨fun _ => ⟨row.offset, row.length, key.1, keyAddr, keyWidth⟩⟩

theorem startCanonicalPairScan {base target encoded table out stack off wire rows s}
    (memory : PairMemory base target encoded table out stack off wire rows s.mem)
    (status : s.status = .Running) (code : s.readReg64 .x0 = 4)
    (sp : s.sp = stack) (aligned : s.sp.toNat % 16 = 0)
    (atTable : s.readReg64 .x23 = table.base + 24)
    (atWire : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (output : s.readReg64 .x21 = out.base)
    (count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size)
    (pc : s.pc = base + 0x11c) :
    let t := pairInitial s
    Steps (program base target) s t ∧ t.pc = base + 0x12c ∧
      PairInvariant base target encoded table out stack off wire rows t ∧
      t.readReg64 .x25 = 3 ∧ t.readReg64 .x26 = 0 ∧ t.readReg64 .x27 = 0 ∧ t.readReg64 .x28 = 0 := by
  have start := initializePairs pc status memory.caller
  have keeping (r : BitVec 5) (small : r.toNat < 25) :
      (pairInitial s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have n25 : r ≠ 25#5 := fun h => by rw [h] at small; contradiction
    have n26 : r ≠ 26#5 := fun h => by rw [h] at small; contradiction
    have n27 : r ≠ 27#5 := fun h => by rw [h] at small; contradiction
    have n28 : r ≠ 28#5 := fun h => by rw [h] at small; contradiction
    simp [pairInitial, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, n25, n26, n27, n28]
  have zero : (pairInitial s).readReg64 .x26 = 0#64 := by
    simp (config := {decide := true}) [pairInitial, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
  refine ⟨start.1, start.2, ⟨memory, status, (keeping 0#5 (by decide)).trans code, sp, aligned,
    (keeping 23#5 (by decide)).trans atTable, (keeping 22#5 (by decide)).trans atWire,
    (keeping 21#5 (by decide)).trans output, (keeping 24#5 (by decide)).trans count,
    fun nonzero => (nonzero zero).elim, ⟨fun nonzero => (nonzero zero).elim⟩⟩, ?_, zero, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [pairInitial, Reg.x25, Reg.x26, Reg.x27, Reg.x28]

theorem runCanonicalPairScan {base target encoded table out stack off wire rows initial}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (inv : PairInvariant base target encoded table out stack off wire rows initial)
    (pc : initial.pc = base + 0x12c)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t n, Steps (program base target) initial t ∧
      PairScanResult base (PairInvariant base target encoded table out stack off wire rows) initial n t ∧
      n ≤ 128 - (initial.readReg64 .x27).toNat := by
  have within := decode_rowsWithin parsed
  exact runPairScan _ inv pc
    (fun _ entry => ⟨entry.status, entry.memory.caller, entry.code,
      pairIterationAccess_ofInvariant loan within entry⟩)
    (fun _ _ _ entry advanced => pairInvariant_afterAdvance loan within entry advanced |>.1)
    copyDisp loadDisp

theorem canonicalPairCursor {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (wf : WellFormed rows wire)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advanced : PairCursorAdvanced base s prepared t) :
    let i := (s.readReg64 .x25).toNat
    (t.readReg64 .x25).toNat = i + 1 + (recordAt rows (i + 1)).items ∧
    i + 2 ≤ (t.readReg64 .x25).toNat ∧ (t.readReg64 .x25).toNat ≤ rows.size ∧
    (t.readReg64 .x27).toNat = (s.readReg64 .x27).toNat + 1 := by
  obtain ⟨active, _, present, setup, result, valid⟩ := advanced
  let i := (s.readReg64 .x25).toNat
  have atValue : i + 1 < rows.size :=
    pairValueIndex_ofTable inv.memory.items inv.count (inv.current active) present
  have before : prepared.readReg64 .x25 = s.readReg64 .x25 :=
    setup.regs 25#5 (by decide) (by decide)
  have valueIndex : (prepared.readReg64 .x25).toNat + 1 < rows.size := by
    rw [before]
    exact atValue
  have tableReg : prepared.readReg64 .x23 = table.base + 24 :=
    (setup.regs 23#5 (by decide) (by decide)).trans inv.atTable
  have writeEffect : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have pOut : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have pSlot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have slotEffect := PairMemoryEffect.slot (base := base) (stack := stack) loan.outValid
    (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) pSlot
  have after := pairMemory_after loan inv.memory (writeEffect.trans slotEffect)
  have address := pairNextValueRow_eq (pairMemory_after loan inv.memory writeEffect).items
    tableReg valueIndex
  have lane := pairTableRow after.items after.tableRead atValue
  have slots := wf.record (i + 1) atValue
  have limit := inv.memory.items.1.2.2.2.2.2.1
  have row : (pairSlotMemory base prepared).read64 (pairNextValueRow prepared + 24#64) =
      BitVec.ofNat 64 (recordAt rows (i + 1)).items := by
    rw [address, before, recordAt, Array.getElem?_eq_getElem atValue]
    exact lane.items
  have cursor : (t.readReg64 .x25).toNat = i + 1 + (recordAt rows (i + 1)).items := by
    rw [result.cursor valid, row, pairNextValueIndex, before]
    have iWord : s.readReg64 .x25 = BitVec.ofNat 64 i := by simp [i]
    rw [iWord]
    change (BitVec.ofNat 64 i + BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (recordAt rows (i + 1)).items).toNat = _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt slots.2.1 limit)
  have count : (t.readReg64 .x27).toNat = (s.readReg64 .x27).toNat + 1 := by
    rw [result.count valid, setup.regs 27#5 (by decide) (by decide), BitVec.toNat_add]
    change ((s.readReg64 .x27).toNat + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt present.1) (by decide))
  exact ⟨cursor, by rw [cursor]; have := slots.1; omega, by rw [cursor]; exact slots.2.1, count⟩

theorem CanonicalPairCapacity {base target encoded table out stack off wire rows s}
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (bounded : rows.size ≤ 237)
    (progress : 3 + 2 * (s.readReg64 .x27).toNat ≤ (s.readReg64 .x25).toNat)
    (cursor : (s.readReg64 .x25).toNat ≤ rows.size) :
    (s.readReg64 .x27).toNat < 128 ∧
    (pairValuePresent s ↔ (s.readReg64 .x25).toNat + 1 < rows.size) := by
  have limit : rows.size < 2 ^ 64 := by omega
  have next : (s.readReg64 .x25 + 1#64).toNat = (s.readReg64 .x25).toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (s.readReg64 .x25).toNat + 1 < 2 ^ 64; omega)
  have count : (s.readReg64 .x27).toNat < 128 := by omega
  exact ⟨count, by simp only [pairValuePresent, count, true_and, next, inv.count,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]⟩

theorem PairScanResult.canonicalTerminal {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (wf : WellFormed rows wire) (bounded : rows.size ≤ 237)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (progress : 3 + 2 * (s.readReg64 .x27).toNat ≤ (s.readReg64 .x25).toNat)
    (cursor : (s.readReg64 .x25).toNat ≤ rows.size) :
    ∃ last, PairInvariant base target encoded table out stack off wire rows last ∧
      PairIterationResult base last t ∧
      (last.readReg64 .x27).toNat = (s.readReg64 .x27).toNat + n ∧
      (last.readReg64 .x27).toNat < 128 ∧
      (pairValuePresent last ↔ (last.readReg64 .x25).toNat + 1 < rows.size) := by
  induction run with
  | stop inv iteration _ =>
    exact ⟨_, inv, iteration, (Nat.add_zero _).symm,
      CanonicalPairCapacity inv bounded progress cursor⟩
  | next inv advanced _ ih =>
    obtain ⟨_, lower, upper, count⟩ := canonicalPairCursor loan wf inv advanced
    obtain ⟨last, finalInv, iteration, total, cap⟩ :=
      ih (by rw [count]; omega) upper
    exact ⟨last, finalInv, iteration, by rw [total, count]; omega, cap⟩

end Discv5.ENRDecode.ARM64
