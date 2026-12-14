import ImportedProofs.Discv5ENRDecode.ARM64PairInvariant
import ImportedProofs.Discv5ENRDecode.ARM64TableSignature
import ImportedProofs.Discv5ENRDecode.ARM64TableSequence

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Rlp.Layout Rlp.Reference

def signatureShape (rows : Array Record) : Prop :=
  1 < rows.size ∧ (recordAt rows 1).kind = .bytes ∧ (recordAt rows 1).length = 64

def sequenceShape (wire : ByteArray) (rows : Array Record) : Prop :=
  let row := recordAt rows 2
  (2 < rows.size ∧ row.kind = .bytes) ∧
    row.length ≤ 8 ∧ (row.length = 0 ∨ wire.data[row.offset]! ≠ 0)

def tableSequenceNumber (wire : ByteArray) (rows : Array Record) : Nat :=
  let row := recordAt rows 2
  Discv5.LoadBE.reference ((List.range row.length).map (fun i => wire.data[row.offset + i]!))

def acceptedPrefix (wire : ByteArray) (rows : Array Record) : Prop :=
  (recordAt rows 0).kind = .list ∧ signatureShape rows ∧ sequenceShape wire rows

structure PrefixRegisters (encoded out : Region) (off : Nat) (s : State) : Prop where
  wire : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off
  output : s.readReg64 .x21 = out.base

theorem continueParsedPrefix {base target encoded table out stack off wire rows a r}
    {p : Rlp.Baseline.Placement} {imm : BitVec 26}
    (returned : Rlp.ARM64.returned p a r)
    (returnPC : p.returnAddress = base + 0x78)
    (tablePtr : a.readReg64 .x20 + 480 = table.base)
    (rc : r.readReg64 .x0 = 0)
    (rsp : r.sp = stack) (aligned : r.sp.toNat % 16 = 0)
    (args : PrefixRegisters encoded out off r)
    (loan : PairLoan base target encoded table out stack)
    (memory : PairMemory base target encoded table out stack off wire rows r.mem)
    (wellFormed : WellFormed rows wire)
    (sigWrite : r.mem.canWrite (r.sp + 104) 8 = true)
    (disp : target .loadBE - (base + 0x110) = imm.signExtend 64 <<< 2)
    (linkAlign : (base + 0x114#64).toNat % 4 = 0) :
    ∃ t, Steps (program base target) r t ∧ t.status = .Running ∧ t.sp = stack ∧
      t.readReg64 .x0 = 4 ∧
      PairMemory base target encoded table out stack off wire rows t.mem ∧
      ((acceptedPrefix wire rows ∧ t.pc = base + 0x11c ∧ PrefixRegisters encoded out off t ∧
        t.readReg64 .x23 = table.base + 24 ∧ t.readReg64 .x24 = BitVec.ofNat 64 rows.size ∧
        t.readReg64 .x19 = r.readReg64 .x19 ∧ t.readReg64 .x20 = r.readReg64 .x20 ∧
        t.mem = (r.mem.write64 (stack + 104#64) (table.base + 56#64)).write64 (out.base + 72#64)
          (BitVec.ofNat 64 (tableSequenceNumber wire rows))) ∨
       (¬ acceptedPrefix wire rows ∧ t.pc = base + 0x494 ∧
          (t.mem = r.mem ∨ t.mem = r.mem.write64 (stack + 104#64) (table.base + 56#64)))) := by
  obtain ⟨root, ranRoot, rootMem, rootSP, rootLive, rootCode, rootTable, rootCount, rootPC, rootRegs⟩ :=
    continueRLPRoot returned returnPC tablePtr rc memory.items wellFormed memory.caller memory.tableRead
  have rootMemory := rootMem.symm ▸ memory
  by_cases list : (recordAt rows 0).kind = .list
  · rw [if_pos list] at rootPC
    have sigAligned : root.spAligned = true := Discv5.Bucket.ARM64.sp_aligned (rootSP.symm ▸ aligned)
    have sigGrant : root.mem.canWrite (root.sp + 104) 8 = true := by rwa [rootMem, rootSP]
    obtain ⟨sig, ranSig, sigSP, sigLive, sigCode, sigPC, sigMem, sigRegs⟩ :=
      continueSignature rootPC rootLive rootMemory.caller rootTable rootCount rootMemory.items
        rootMemory.tableRead sigAligned sigGrant
    have sigStack : sig.sp = stack := sigSP.trans (rootSP.trans rsp)
    by_cases shape : signatureShape rows
    · have shape' := show 1 < rows.size ∧ (recordAt rows 1).kind = .bytes ∧
          (recordAt rows 1).length = 64 from shape
      rw [if_pos shape'] at sigPC sigMem
      have sigMemoryEq : sig.mem = r.mem.write64 (stack + 104#64) (table.base + 56#64) := by
        rw [sigMem, rootMem, rootSP, rsp]
        rfl
      have sigMemory : PairMemory base target encoded table out stack off wire rows sig.mem := pairMemory_after loan memory (by
        rw [sigMemoryEq]
        exact PairMemoryEffect.saveSignature)
      have sigOut : sig.readReg64 .x21 = out.base := by
        exact (sigRegs 21#5 (by decide) (by decide)).trans
          ((rootRegs 21#5 (by decide) (by decide)).trans args.output)
      have sigWire : sig.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off := by
        exact (sigRegs 22#5 (by decide) (by decide)).trans
          ((rootRegs 22#5 (by decide) (by decide)).trans args.wire)
      have sigTable : sig.readReg64 .x23 = table.base + 24 :=
        (sigRegs 23#5 (by decide) (by decide)).trans rootTable
      have sigCount : sig.readReg64 .x24 = BitVec.ofNat 64 rows.size :=
        (sigRegs 24#5 (by decide) (by decide)).trans rootCount
      have write : sig.mem.canWrite (sig.readReg64 .x21 + 72) 8 = true := by
        rw [sigOut]
        exact caller_region_write _ out loan.outValid sigMemory.outputWrite 72 8 (by
          have := loan.outFit
          omega)
      have apart : ∀ i < (program base target).code.length, ∀ j < 8,
          base + BitVec.ofNat 64 i ≠ sig.readReg64 .x21 + 72 + BitVec.ofNat 64 j := by
        intro i hi j hj eq
        apply loan.codeOut i hi
        rw [eq, sigOut, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = (72 : BitVec 64) from rfl,
          ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ loan.outValid _ (by have := loan.outFit; omega)
      obtain ⟨seq, ranSeq, seqLive, seqSP, seqPC, seqMem, seqCode, seqRegs⟩ :=
        continueSequence sigPC sigLive sigMemory.caller sigTable sigCount sigMemory.items wellFormed
          sigMemory.tableRead sigMemory.input sigWire sigMemory.wireRead disp sigMemory.loadImage
          loan.loadExtent (by rw [sigSP, rootSP]; exact aligned) linkAlign write apart
      have path := appendSteps (appendSteps ranRoot ranSig) ranSeq
      by_cases sequence : sequenceShape wire rows
      · have sequence' : (2 < rows.size ∧ (recordAt rows 2).kind = .bytes) ∧
            (recordAt rows 2).length ≤ 8 ∧ ((recordAt rows 2).length = 0 ∨
              wire.data[(recordAt rows 2).offset]! ≠ 0) := sequence
        simp only [if_pos sequence', sigOut] at seqPC seqMem seqCode
        have published : PairMemory base target encoded table out stack off wire rows seq.mem :=
          pairMemory_after loan sigMemory (by
            rw [seqMem]
            exact PairMemoryEffect.writeSequence loan.outValid (Nat.le_trans (by decide) loan.outFit))
        exact ⟨seq, path, seqLive, seqSP.trans sigStack, seqCode, published, .inl
          ⟨⟨list, shape, sequence⟩, seqPC, ⟨(seqRegs 22#5 (by decide) (by decide)).trans sigWire,
            (seqRegs 21#5 (by decide) (by decide)).trans sigOut⟩,
            (seqRegs 23#5 (by decide) (by decide)).trans sigTable,
            (seqRegs 24#5 (by decide) (by decide)).trans sigCount,
            (seqRegs 19#5 (by decide) (by decide)).trans
              ((sigRegs 19#5 (by decide) (by decide)).trans (rootRegs 19#5 (by decide) (by decide))),
            (seqRegs 20#5 (by decide) (by decide)).trans
              ((sigRegs 20#5 (by decide) (by decide)).trans (rootRegs 20#5 (by decide) (by decide))),
            by rw [seqMem, sigMemoryEq]; rfl⟩⟩
      · have sequence' : ¬ ((2 < rows.size ∧ (recordAt rows 2).kind = .bytes) ∧
            (recordAt rows 2).length ≤ 8 ∧ ((recordAt rows 2).length = 0 ∨
              wire.data[(recordAt rows 2).offset]! ≠ 0)) := sequence
        simp only [if_neg sequence'] at seqPC seqMem seqCode
        exact ⟨seq, path, seqLive, seqSP.trans sigStack, seqCode.trans (sigCode.trans rootCode),
          seqMem.symm ▸ sigMemory, .inr ⟨fun h => sequence h.2.2, seqPC, .inr (seqMem.trans sigMemoryEq)⟩⟩
    · have shape' : ¬ (1 < rows.size ∧ (recordAt rows 1).kind = .bytes ∧
          (recordAt rows 1).length = 64) := shape
      rw [if_neg shape'] at sigPC sigMem
      exact ⟨sig, appendSteps ranRoot ranSig, sigLive, sigStack, sigCode.trans rootCode,
        sigMem.symm ▸ rootMemory, .inr ⟨fun h => shape h.2.1, sigPC, .inl (sigMem.trans rootMem)⟩⟩
  · rw [if_neg list] at rootPC
    exact ⟨root, ranRoot, rootLive, rootSP.trans rsp, rootCode, rootMemory,
      .inr ⟨fun h => list h.1, rootPC, .inl rootMem⟩⟩

theorem scanParsedRecord {base target encoded table out stack off wire rows a r}
    {p : Rlp.Baseline.Placement} {seqImm copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (returned : Rlp.ARM64.returned p a r)
    (returnPC : p.returnAddress = base + 0x78)
    (tablePtr : a.readReg64 .x20 + 480 = table.base)
    (rc : r.readReg64 .x0 = 0)
    (rsp : r.sp = stack) (aligned : r.sp.toNat % 16 = 0)
    (args : PrefixRegisters encoded out off r)
    (loan : PairLoan base target encoded table out stack)
    (memory : PairMemory base target encoded table out stack off wire rows r.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (sigWrite : r.mem.canWrite (r.sp + 104) 8 = true)
    (seqDisp : target .loadBE - (base + 0x110) = seqImm.signExtend 64 <<< 2)
    (linkAlign : (base + 0x114#64).toNat % 4 = 0)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) r t ∧
      ((¬ acceptedPrefix wire rows ∧ t.pc = base + 0x494 ∧ t.status = .Running ∧ t.sp = stack ∧
          t.readReg64 .x0 = 4 ∧ PairMemory base target encoded table out stack off wire rows t.mem ∧
          (t.mem = r.mem ∨ t.mem = r.mem.write64 (stack + 104#64) (table.base + 56#64))) ∨
        (acceptedPrefix wire rows ∧ ∃ start n, n ≤ 128 ∧
          start.readReg64 .x25 = 3 ∧ start.readReg64 .x26 = 0 ∧ start.readReg64 .x27 = 0 ∧ start.readReg64 .x28 = 0 ∧
          start.readReg64 .x19 = r.readReg64 .x19 ∧ start.readReg64 .x20 = r.readReg64 .x20 ∧
          start.mem = (r.mem.write64 (stack + 104#64) (table.base + 56#64)).write64 (out.base + 72#64)
            (BitVec.ofNat 64 (tableSequenceNumber wire rows)) ∧
          PairScanResult base (PairInvariant base target encoded table out stack off wire rows) start n t)) := by
  obtain ⟨prefixState, before, running, sp, code, resources, branch⟩ :=
    continueParsedPrefix returned returnPC tablePtr rc rsp aligned args loan memory
      (Discv5.RLPDecode.canonical_table parsed).1 sigWrite seqDisp linkAlign
  rcases branch with success | failure
  · obtain ⟨shape, pc, regs, atTable, count, x19, x20, initialMem⟩ := success
    have startAlign : prefixState.sp.toNat % 16 = 0 := by rw [sp, ← rsp]; exact aligned
    obtain ⟨steps, startPC, inv, cursor, sentinel, zeroCount, zeroMask⟩ :=
      startCanonicalPairScan resources running code sp startAlign atTable regs.wire regs.output count pc
    obtain ⟨t, n, scan, result, bound⟩ := runCanonicalPairScan loan parsed inv startPC copyDisp loadDisp
    exact ⟨t, appendSteps (appendSteps before steps) scan,
      .inr ⟨shape, pairInitial prefixState, n, Nat.le_trans bound (Nat.sub_le _ _),
        cursor, sentinel, zeroCount, zeroMask,
        by simpa (config := {decide := true}) [pairInitial, Reg.x19, Reg.x25, Reg.x26, Reg.x27, Reg.x28] using x19,
        by simpa (config := {decide := true}) [pairInitial, Reg.x20, Reg.x25, Reg.x26, Reg.x27, Reg.x28] using x20,
        initialMem, result⟩⟩
  · exact ⟨prefixState, before, .inl ⟨failure.1, failure.2.1, running, sp, code, resources, failure.2.2⟩⟩

end Discv5.ENRDecode.ARM64
