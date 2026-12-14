import ImportedProofs.Discv5ENRDecode.ARM64ParserFrame
import ImportedProofs.Discv5ENRDecode.ARM64PairExit

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

inductive ParserContinuation (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray)
    (returned : State) : State → Prop where
  | malformed (t : State) (failure : Rlp.Reference.Status) :
      Discv5.RLPDecode.reference .enr wire = .error failure →
      t.pc = base + 0x494 → t.status = .Running → t.sp = stack →
      t.readReg64 .x0 = 4 → t.mem = returned.mem →
      (program base target).CodeLoaded t.mem →
      ParserContinuation base target encoded table out stack off wire returned t
  | prefix (t : State) (rows : Array Record) :
      Discv5.RLPDecode.reference .enr wire = .ok rows →
      ¬ acceptedPrefix wire rows →
      t.pc = base + 0x494 → t.status = .Running → t.sp = stack →
      t.readReg64 .x0 = 4 → PairMemory base target encoded table out stack off wire rows t.mem →
      (t.mem = returned.mem ∨ t.mem = returned.mem.write64 (stack + 104#64) (table.base + 56#64)) →
      ParserContinuation base target encoded table out stack off wire returned t
  | pairs (t : State) (rows : Array Record) (start : State) (n : Nat) :
      Discv5.RLPDecode.reference .enr wire = .ok rows →
      acceptedPrefix wire rows →
      n ≤ 128 →
      start.readReg64 .x25 = 3 → start.readReg64 .x26 = 0 → start.readReg64 .x27 = 0 → start.readReg64 .x28 = 0 →
      start.readReg64 .x19 = returned.readReg64 .x19 → start.readReg64 .x20 = returned.readReg64 .x20 →
      start.mem = (returned.mem.write64 (stack + 104#64) (table.base + 56#64)).write64
        (out.base + 72#64) (BitVec.ofNat 64 (tableSequenceNumber wire rows)) →
      PairScanResult base (PairInvariant base target encoded table out stack off wire rows) start n t →
      ParserContinuation base target encoded table out stack off wire returned t


theorem ParserContinuation.frame {base target encoded table out stack off wire r t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire r t)
    {a : BitVec 64} (outApart : ¬ out.Contains a) (savedApart : ¬ Within (stack + 96#64) 16 a) :
    t.mem.cells a = r.mem.cells a := by
  have awaySignature : ∀ j < 8, a ≠ stack + 104#64 + BitVec.ofNat 64 j := by
    intro j hi same
    apply savedApart
    refine ⟨8 + j, by omega, ?_⟩
    rw [same, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
    rfl
  have awayWidth : ¬ Within (stack + 96#64) 8 a :=
    fun ⟨j, hi, eq⟩ => savedApart ⟨j, by omega, eq⟩
  cases cont with
  | malformed _ _ _ _ _ _ memory _ =>
    exact congrArg (fun m : Memory => m.cells a) memory
  | «prefix» _ _ _ _ _ _ _ _ changed =>
    rcases changed with same | write
    · exact congrArg (fun m : Memory => m.cells a) same
    · rw [write]
      exact writeWord_outside _ _ _ awaySignature
  | pairs _ _ _ _ _ _ _ _ _ _ _ _ startMem scan =>
    have step := (scan.exit loan).untouched a outApart awayWidth
    rw [startMem] at step
    refine step.trans ((writeWord_outside _ _ _ ?_).trans (writeWord_outside _ _ _ awaySignature))
    intro i hi same
    exact outApart (sliceInRegion loan.outValid (off := 72)
      (Nat.le_trans (by decide) loan.outFit) ⟨i, hi, same⟩)

theorem ParserContinuation.exitInfo {base target encoded table out stack off wire r t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire r t) :
    t.status = .Running ∧ t.sp = stack ∧ t.readReg64 .x0 = 4 ∧
      (program base target).CodeLoaded t.mem ∧ (t.pc = base + 0x494 ∨ t.pc = base + 0x3c8) := by
  cases cont with
  | malformed _ _ pc live sp code _ loaded => exact ⟨live, sp, code, loaded, .inl pc⟩
  | «prefix» _ _ _ pc live sp code mem _ => exact ⟨live, sp, code, mem.caller, .inl pc⟩
  | pairs _ _ _ _ _ _ _ _ _ _ _ _ _ scan =>
    have exit := scan.exit loan
    exact ⟨exit.live, exit.sp, exit.status, exit.memory.caller,
      exit.branches.elim .inl (fun success => .inr success.1)⟩

theorem continueLinkedParser {base target encoded table out stack off wire a r}
    {p : Rlp.Baseline.Placement} {seqImm copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (returned : Rlp.ARM64.returned p a r)
    (returnPC : p.returnAddress = base + 0x78)
    (tableReg : a.readReg64 .x20 + 480 = table.base)
    (wireReg : a.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (outReg : a.readReg64 .x21 = out.base)
    (aSP : a.sp = stack) (aligned : a.sp.toNat % 16 = 0)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (capacity : table.bytes = Discv5.RLPDecode.Site.enr.itemsSize)
    (result : (Discv5.RLPDecode.Invocation.mk .enr encoded table off wire admitted capacity
      (by simp)).resultAt r.mem.read8 (r.readReg64 .x0).toNat)
    (loan : PairLoan base target encoded table out stack)
    (frame : ParserReadFrame base target encoded table out stack)
    (grants : ParserGrants base target encoded table out stack off wire a.mem)
    (outputRead : ∀ addr, out.Contains addr → a.mem.canRead addr 1 = true)
    (cells : ∀ addr, ¬ table.Contains addr → r.mem.cells addr = a.mem.cells addr)
    (read : ∀ addr count, a.mem.canRead addr count = true → r.mem.canRead addr count = true)
    (published : ∀ rows, rlp_decode wire table.bytes = .ok rows → ItemsAt r.mem.read8 table 24 rows →
      PublishedTable r.mem table rows)
    (seqDisp : target .loadBE - (base + 0x110) = seqImm.signExtend 64 <<< 2)
    (linkAlign : (base + 0x114#64).toNat % 4 = 0)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) r t ∧
      ParserContinuation base target encoded table out stack off wire r t := by
  obtain ⟨running, pc, sp, scalar, _⟩ := (show Rlp.ARM64.returned p a r from returned)
  have atStack : r.sp = stack := sp.trans aSP
  cases parsed : Discv5.RLPDecode.reference .enr wire with
  | error failure =>
    simp only [Discv5.RLPDecode.Invocation.resultAt, parsed] at result
    have bad : r.readReg64 .x0 ≠ 0 := by
      intro eq
      exact result.2.1 (congrArg BitVec.toNat eq)
    have caller : (program base target).CodeLoaded r.mem := by
      obtain ⟨align, valid, image⟩ := codeLoaded_iff.mp grants.caller
      refine codeLoaded_iff.mpr ⟨align, valid, fun i hi => ?_⟩
      have same : r.mem.cells ((program base target).base + BitVec.ofNat 64 i) =
          a.mem.cells ((program base target).base + BitVec.ofNat 64 i) := cells _ (frame.caller i hi)
      simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using image i hi
    obtain ⟨t, steps, memory, stackEq, live, status, _, branch, _⟩ :=
      rlpReturnGate (pc.trans returnPC) running caller
    exact ⟨t, steps, .malformed t failure parsed (by simpa only [if_neg bad] using branch)
      live (stackEq.trans atStack) status memory (memory.symm ▸ caller)⟩
  | ok rows =>
    simp only [Discv5.RLPDecode.Invocation.resultAt, parsed] at result
    have nativeStatus : r.readReg64 .x0 = 0 := BitVec.eq_of_toNat_eq result.1
    have supplier : rlp_decode wire table.bytes = .ok rows := by
      rw [capacity]
      exact parsed
    have memory := pairMemory_afterParser frame cells read grants.input result.2.1
      grants.wireRead (published rows supplier result.2.1) outputRead grants.outputWrite grants.savedPerm grants.savedWrite
      grants.caller grants.keyTable grants.loadImage grants.copyImage
    have args : PrefixRegisters encoded out off r := by
      exact ⟨(show r.readReg64 .x22 = a.readReg64 .x22 from congrFun scalar ⟨4, by decide⟩).trans wireReg,
        (show r.readReg64 .x21 = a.readReg64 .x21 from congrFun scalar ⟨3, by decide⟩).trans outReg⟩
    have sigWrite : r.mem.canWrite (r.sp + 104) 8 = true := by
      have same (j : Nat) (bound : j < 8) :
          r.mem.cells (stack + 104#64 + BitVec.ofNat 64 j) =
            a.mem.cells (stack + 104#64 + BitVec.ofNat 64 j) := by
        apply cells
        apply frame.stackApart
        refine ⟨8 + j, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
        rfl
      change r.mem.canWrite (r.sp + 104#64) 8 = true
      rw [atStack, Memory.canWrite, Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same]
      exact grants.sigWrite
    obtain ⟨t, steps, branch⟩ := scanParsedRecord returned returnPC tableReg nativeStatus atStack
      (sp.symm ▸ aligned) args loan memory parsed sigWrite seqDisp linkAlign copyDisp loadDisp
    rcases branch with ⟨bad, endPC, live, endStack, status, keep, changed⟩ |
      ⟨good, start, n, bound, cursor, sentinel, count, mask, x19, x20, initialMem, scan⟩
    · exact ⟨t, steps, .prefix t rows parsed bad endPC live endStack status keep changed⟩
    · exact ⟨t, steps, .pairs t rows start n parsed good bound cursor sentinel count mask x19 x20 initialMem scan⟩

end Discv5.ENRDecode.ARM64
