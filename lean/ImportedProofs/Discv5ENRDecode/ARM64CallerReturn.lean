import ImportedProofs.Discv5ENRDecode.ARM64AdmittedParser
import ImportedProofs.Discv5ENRDecode.ARM64CallerLayout
import ImportedProofs.Discv5ENRDecode.ARM64LockedAuthentication
import ImportedProofs.Discv5ENRDecode.ARM64LockedPairRejection
import ImportedProofs.Discv5ENRDecode.ARM64SavedFrame
import ImportedProofs.Discv5ENRDecode.ARM64LockedPublication

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)

open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)

theorem parserKeepsReturnFrame {encoded scratch table out stack : Region} {initial entered parsed : State}
    (layout : CallerLayout encoded scratch out stack)
    (frame : SavedReturnFrame initial entered)
    (sp : parsed.sp = entered.sp)
    (stackPointer : entered.sp = stack.base + 1856#64)
    (tableAt : table.base = scratch.base + 480#64)
    (tableFits : 480 + table.bytes ≤ scratch.bytes)
    (parserCells : ∀ a, ¬ out.Contains a → ¬ table.Contains a → ¬ Within (entered.sp + 96#64) 16 a →
      parsed.mem.cells a = entered.mem.cells a) :
    SavedReturnFrame initial parsed := by
  apply frame.transport sp
  intro i hi
  have inStack : stack.Contains (entered.sp + BitVec.ofNat 64 i) := by
    rw [stackPointer, BitVec.add_assoc, ← show BitVec.ofNat 64 1856 = 1856#64 from rfl, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset stack layout.stackValid _ (by
      rw [layout.stackWidth]
      omega)
  apply parserCells
  · exact fun hit => layout.outputStack _ ⟨hit, inStack⟩
  · intro hit
    have within := regionWithin hit
    rw [tableAt] at within
    exact layout.scratchStack _ ⟨sliceInRegion layout.scratchValid (off := 480) tableFits within, inStack⟩
  · have first : Within (entered.sp + BitVec.ofNat 64 0) 96 (entered.sp + BitVec.ofNat 64 i) :=
      ⟨i, hi, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    exact differentSlices (a := 0) (b := 96) (m := 16) (by decide) (by decide) first

theorem requiredKeysGateKeepsReturnFrame {initial s : State} {base : BitVec 64}
    (frame : SavedReturnFrame initial s) :
    SavedReturnFrame initial (requiredKeysGate base s) := by
  apply frame.transport
  · simp only [requiredKeysGate, State.setPC, State.setPState]
  · intro i hi
    simp only [requiredKeysGate, State.setPC, State.setPState]

theorem pointKeepsReturnFrame {base target encoded table out stack off wire rows returned s n initial point}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (isolation : AuthenticationIsolation encoded table out s)
    (frame : SavedReturnFrame initial s)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point) :
    SavedReturnFrame initial (decompressReturnGate base point) := by
  apply frame.transport (afterDecompressRegisters serial).sp
  intro i hi
  exact afterDecompressFrame serial (isolation.savedProtected loan auth.outReg ⟨i, by omega, rfl⟩)

theorem readyKeepsReturnFrame {base target encoded table out stack off wire rows returned s n initial}
    {point node signed rebuilt ready : State} {calls : Discv5.Hash.ARM64.CallWords}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (isolation : AuthenticationIsolation encoded table out s)
    (frame : SavedReturnFrame initial s)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
    (signature : SignatureCopied node signed)
    (reconstruction : ContentRebuilt base target signed rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target signed)).length ≤ 309)
    (digested : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (contentHashEntry base target rebuilt) ready) :
    SavedReturnFrame initial ready := by
  have nodeRegs := afterPointHashRegisters serial nodeHash
  have signedRegs := nodeRegs.trans (afterSignatureRegisters signature)
  have rebuiltRegs := signedRegs.trans (afterRebuildRegisters reconstruction)
  have readyRegs := rebuiltRegs.trans (afterContentHashRegisters digested)
  apply frame.transport readyRegs.sp
  intro i hi
  have protectedCell := isolation.savedProtected loan auth.outReg ⟨i, by omega, rfl⟩
  have outside : ¬ AuthenticationScratchWrites s (s.sp + BitVec.ofNat 64 i) :=
    fun hit => protectedCell hit.subset
  exact (afterContentHashFrame rebuiltRegs digested outside).trans
    ((afterRebuildFrame signedRegs reconstruction width outside).trans
      ((afterSignatureFrame nodeRegs signature outside).trans (afterPointHashFrame serial nodeHash protectedCell)))

theorem returnRejectedParser {base target encoded table out stack off wire returned s initial}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (reject : s.pc = base + 0x494)
    (frame : SavedReturnFrame initial s)
    {capacity : Nat} (enough : 10240 ≤ capacity) :
    ∃ final, Steps (program base target) s final ∧
      AuthenticationReturn initial final (outcomeStatus (reference capacity wire)) ∧
      final.mem = s.mem := by
  obtain ⟨live, _, status, image, _⟩ := cont.exitInfo loan
  rw [cont.rejectReference loan admitted reject enough]
  exact returnUnauthenticated reject live image status frame


structure AuthenticationCalls (base : BitVec 64) (target : Callee → BitVec 64) where
  decompressImm : BitVec 26
  pointImm : BitVec 26
  signatureImm : BitVec 26
  headerImm : BitVec 26
  copyImm : BitVec 26
  contentImm : BitVec 26
  verifyImm : BitVec 26
  decompress : target .decompress - (base + 0x3dc) = decompressImm.signExtend 64 <<< 2
  point : target .hash - (base + 0x3fc) = pointImm.signExtend 64 <<< 2
  signature : target .copy - (base + 0x414) = signatureImm.signExtend 64 <<< 2
  header : target .rlpHeader - (base + 0x440) = headerImm.signExtend 64 <<< 2
  copy : target .copy - (base + 0x44c) = copyImm.signExtend 64 <<< 2
  content : target .hash - (base + 0x464) = contentImm.signExtend 64 <<< 2
  verify : target .verify - (base + 0x478) = verifyImm.signExtend 64 <<< 2

structure AuthenticationGrants (base : BitVec 64) (target : Callee → BitVec 64)
    (copy sha keccak : BitVec 64) (calls : Discv5.Hash.ARM64.CallWords)
    (initial s : State) : Prop where
  decompress : s.readReg64 .x28 = 3 → DecompressCallGrants
    (decompressEntry base target (requiredKeysGate base s))
  digest : ∀ point, SerialResult (decompressEntry base target (requiredKeysGate base s)) point →
    s.readReg64 .x28 = 3 →
    (∀ a, point.mem.perm a = s.mem.perm a) →
    point.readReg64 .x0 = 0 →
    (∀ i < 64, point.mem.isLazyFree
      ((decompressEntry base target (requiredKeysGate base s)).readReg64 .x1 + BitVec.ofNat 64 i) = false) →
    DigestCallGrants base target copy sha keccak calls (decompressReturnGate base point)
  verify : ∀ point node signed rebuilt ready,
    SerialResult (decompressEntry base target (requiredKeysGate base s)) point →
    s.readReg64 .x28 = 3 →
    (∀ a, point.mem.perm a = s.mem.perm a) →
    point.readReg64 .x0 = 0 →
    PublishedHash (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node →
    SignatureCopied node signed → ContentRebuilt base target signed rebuilt →
    PublishedHash (target .hash) calls (contentHashEntry base target rebuilt) ready →
    VerifyCallGrants base target initial ready

theorem finishAdmittedDecode {base target encoded table out stack off wire r s initial}
    {copy sha keccak : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire r s)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (zero : ∀ i < 3208, r.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    (frame : SavedReturnFrame initial s)
    (isolation : s.pc = base + 0x3c8 → AuthenticationIsolation encoded table out s)
    (bindings : AuthenticationCalls base target)
    (grants : s.pc = base + 0x3c8 → AuthenticationGrants base target copy sha keccak calls initial s)
    (fpcr : BitVec 32) {capacity : Nat} (enough : 10240 ≤ capacity) :
    ∃ final, Steps (program base target) s final ∧
      AuthenticationReturn initial final (outcomeStatus (reference capacity wire)) ∧
      checkedPublication out final (reference capacity wire) ∧
      (∀ a, (s.pc = base + 0x3c8 → ¬ AuthenticationWrites s a) → final.mem.cells a = s.mem.cells a) := by
  rcases (cont.exitInfo loan).2.2.2.2 with rejected | auth
  · obtain ⟨final, path, returned, memory⟩ := returnRejectedParser loan cont admitted rejected frame enough
    refine ⟨final, path, returned, ?_, fun a _ => congrArg (fun m : Memory => m.cells a) memory⟩
    rw [cont.rejectReference loan admitted rejected enough]
    trivial
  · obtain ⟨rows, n, _, _, entry⟩ := cont.authentication loan auth
    have resources := grants auth
    obtain ⟨final, path, result⟩ := authenticateParsedRecord loan entry bindings.decompress bindings.point
      bindings.signature bindings.header bindings.copy bindings.content bindings.verify resources.decompress
      (fun _ => requiredKeysGateKeepsReturnFrame frame)
      (fun _ serial _ => pointKeepsReturnFrame loan entry (isolation auth) frame serial)
      resources.digest resources.verify fpcr
    obtain ⟨returned, output, untouched⟩ := cont.authenticationResult loan auth admitted.2 (isolation auth) result enough
    refine ⟨final, path, returned, ?_, fun a outside => untouched a (outside auth)⟩
    cases status : reference capacity wire with
    | bufferTooSmall | invalidRecord => trivial
    | checked record =>
      obtain ⟨endpoint, gap⟩ := cont.completedEndpoints loan auth (isolation auth) zero untouched status
      have tail := cont.completedLockedPairTail loan auth admitted.2 (isolation auth) zero untouched status
      rw [status] at output
      exact checked_allBytes output endpoint gap tail


theorem finishAfterAdmittedParser {base target encoded scratch table out stack off wire r s initial entered}
    {copy sha keccak : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords}
    (layout : CallerLayout encoded scratch out stack)
    (stackPointer : entered.sp = stack.base + 1856#64)
    (scratchReg : entered.readReg64 .x1 = scratch.base)
    (tableAt : table.base = scratch.base + 480#64)
    (tableFits : 480 + table.bytes ≤ scratch.bytes)
    (loan : PairLoan base target encoded table out entered.sp)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (enteredFrame : SavedReturnFrame initial entered)
    (parserPath : Steps (program base target) entered s)
    (cont : ParserContinuation base target encoded table out entered.sp off wire r s)
    (parserScratch : r.readReg64 .x20 = entered.readReg64 .x1)
    (zero : ∀ i < 3208, r.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    (parserCells : ∀ a, ¬ out.Contains a → ¬ table.Contains a → ¬ Within (entered.sp + 96#64) 16 a →
      s.mem.cells a = entered.mem.cells a)
    (bindings : AuthenticationCalls base target)
    (grants : s.pc = base + 0x3c8 → AuthenticationGrants base target copy sha keccak calls initial s)
    (fpcr : BitVec 32) {capacity : Nat} (enough : 10240 ≤ capacity) :
    ∃ final, Steps (program base target) entered final ∧
      AuthenticationReturn initial final (outcomeStatus (reference capacity wire)) ∧
      checkedPublication out final (reference capacity wire) ∧
      (∀ a, ¬ stack.Contains a → ¬ scratch.Contains a → ¬ out.Contains a →
        final.mem.cells a = entered.mem.cells a) ∧ Steps (program base target) s final := by
  have saved := parserKeepsReturnFrame layout enteredFrame (cont.exitInfo loan).2.1
    stackPointer tableAt tableFits parserCells
  have authRegs (pc : s.pc = base + 0x3c8) :
      s.readReg64 .x20 = scratch.base ∧ s.readReg64 .x21 = out.base ∧ s.sp = stack.base + 1856#64 := by
    obtain ⟨rows, n, _, _, auth⟩ := cont.authentication loan pc
    exact ⟨auth.scratch.trans (parserScratch.trans scratchReg), auth.outReg, auth.sp.trans stackPointer⟩
  have isolation (pc : s.pc = base + 0x3c8) :=
    layout.authenticationIsolation (authRegs pc).1 (authRegs pc).2.2 tableAt tableFits
  obtain ⟨final, rest, returned, output, tailFrame⟩ := finishAdmittedDecode loan cont admitted zero saved isolation
    bindings grants fpcr enough
  refine ⟨final, appendSteps parserPath rest, returned, output, ?_, rest⟩
  intro a stackApart scratchApart outApart
  have tableApart : ¬ table.Contains a := by
    intro hit
    have within := regionWithin hit
    rw [tableAt] at within
    exact scratchApart (sliceInRegion layout.scratchValid (off := 480) tableFits within)
  have tempApart : ¬ Within (entered.sp + 96#64) 16 a := by
    rw [stackPointer, BitVec.add_assoc]
    intro hit
    apply stackApart
    exact sliceInRegion layout.stackValid (off := 1952) (by rw [layout.stackWidth]) hit
  refine (tailFrame a ?_).trans (parserCells a outApart tableApart tempApart)
  intro pc writable
  obtain ⟨scratchPtr, outPtr, stackPtr⟩ := authRegs pc
  have belongs := layout.authenticationWrites_inRegions scratchPtr outPtr stackPtr (by omega)
    loan.outValid (Nat.le_trans (by decide) loan.outFit) writable
  exact belongs.elim stackApart (fun hit => hit.elim scratchApart outApart)

end Discv5.ENRDecode.ARM64
