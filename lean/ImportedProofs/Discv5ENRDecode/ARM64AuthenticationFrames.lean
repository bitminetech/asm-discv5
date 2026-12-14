import ImportedProofs.Discv5ENRDecode.ARM64LockedVerification

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)
open Crypto.ARM64.Imported (nonvolatile)
open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)
open Discv5.Copy.ARM64 (readBytes readBytes_length writeBytes_outside)
open Discv5.Hash.ARM64 (stackOwned digestRegion)
open Discv5.RLPHeader.ARM64 (output)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem regionWithin {r : Region} {a : BitVec 64} (found : r.Contains a) :
    Within r.base r.bytes a := by
  obtain ⟨lower, upper⟩ := found
  refine ⟨a.toNat - r.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have sum : r.base.toNat + (a.toNat - r.base.toNat) = a.toNat := by omega
  have diff : a.toNat - r.base.toNat < 2^64 := by have := a.isLt; omega
  rw [Nat.mod_eq_of_lt diff, sum, Nat.mod_eq_of_lt a.isLt]

theorem withinLater {base : BitVec 64} {off width limit : Nat} {p : BitVec 64}
    (fit : off + width ≤ limit)
    (here : Within (base + BitVec.ofNat 64 off) width p) : Within base limit p := by
  obtain ⟨i, hi, address⟩ := here
  refine ⟨off + i, by omega, ?_⟩
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem differentSlices {base : BitVec 64} {a b n m : Nat} {p : BitVec 64}
    (after : a + n ≤ b) (limit : b + m ≤ 2 ^ 64) (first : Within (base + BitVec.ofNat 64 a) n p) :
    ¬ Within (base + BitVec.ofNat 64 b) m p := by
  rintro ⟨j, hj, atB⟩
  obtain ⟨i, hi, atA⟩ := first
  have eq := atA.symm.trans atB
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  have natEq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b + j < 2 ^ 64 by omega)] at natEq
  omega

private theorem nestedStack {sp : BitVec 64} {width : Nat} (room : width ≤ 1856)
    {a : BitVec 64} (here : Within (sp - BitVec.ofNat 64 width) width a) :
    Within (sp - 1856#64) 1856 a := by
  have base : sp - BitVec.ofNat 64 width = sp - 1856#64 + BitVec.ofNat 64 (1856 - width) := by
    have sum : BitVec.ofNat 64 (1856 - width) + BitVec.ofNat 64 width = 1856#64 := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel room]
    apply (BitVec.add_left_inj (BitVec.ofNat 64 width)).mp
    rw [BitVec.sub_add_cancel, BitVec.add_assoc, sum, BitVec.sub_add_cancel]
  rw [base] at here
  exact withinLater (by omega) here

def AuthenticationWrites (s : State) (p : BitVec 64) : Prop :=
  Within (s.sp - 1856#64) 1856 p ∨ Within (s.readReg64 .x20) 480 p ∨
    Within (s.readReg64 .x21) 32 p ∨ Within (s.readReg64 .x21 + 128#64) 8 p

def AuthenticationScratchWrites (s : State) (p : BitVec 64) : Prop :=
  Within (s.sp - 1856#64) 1856 p ∨ Within (s.readReg64 .x20) 480 p

theorem AuthenticationScratchWrites.subset {s p} :
    AuthenticationScratchWrites s p → AuthenticationWrites s p := by
  rintro (stack | scratch)
  · exact .inl stack
  · exact .inr (.inl scratch)

structure AuthenticationRegisters (start finish : State) : Prop where
  sp : finish.sp = start.sp
  scratch : finish.readReg64 .x20 = start.readReg64 .x20
  out : finish.readReg64 .x21 = start.readReg64 .x21
  wire : finish.readReg64 .x22 = start.readReg64 .x22
  table : finish.readReg64 .x23 = start.readReg64 .x23

theorem AuthenticationRegisters.trans {a b c : State} (first : AuthenticationRegisters a b)
    (last : AuthenticationRegisters b c) : AuthenticationRegisters a c :=
  ⟨last.sp.trans first.sp, last.scratch.trans first.scratch, last.out.trans first.out,
    last.wire.trans first.wire, last.table.trans first.table⟩

theorem afterDecompressRegisters {base target s point}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point) :
    AuthenticationRegisters s (decompressReturnGate base point) := by
  exact ⟨serial.stackRestored, serial.preserved ⟨3, by decide⟩, serial.preserved ⟨4, by decide⟩,
    serial.preserved ⟨5, by decide⟩, serial.preserved ⟨6, by decide⟩⟩

theorem afterDecompressScratchFrame {base target s point}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a) :
    (decompressReturnGate base point).mem.cells a =
      (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).cells a := by
  let call := decompressEntry base target (requiredKeysGate base s)
  have noStack : ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.stack call).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within (s.sp - 704#64) 704 a at here
    exact outside (.inl (nestedStack (width := 704) (by decide) here))
  have noPoint : ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.output call).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within (s.readReg64 .x20 + BitVec.ofNat 64 376) 64 a at here
    exact outside (.inr (withinLater (by decide) here))
  exact serial.outside a noStack noPoint

theorem afterDecompressFrame {base target s point}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    {a : BitVec 64} (outside : ¬ AuthenticationWrites s a) :
    (decompressReturnGate base point).mem.cells a = s.mem.cells a := by
  rw [afterDecompressScratchFrame serial (fun hit => outside hit.subset)]
  exact writeWord_outside _ _ _ (fun i hi same => outside (.inr (.inr (.inr ⟨i, hi, same⟩))))

theorem afterPointHashScratchFrame {base target s point node} {calls : Discv5.Hash.ARM64.CallWords}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a)
    (outDigest : ¬ Within (s.readReg64 .x21) 32 a) :
    node.mem.cells a =
      (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).cells a := by
  obtain ⟨sp, _, out, _, _⟩ := afterDecompressRegisters serial
  have own : ¬ (stackOwned (pointHashEntry base target (decompressReturnGate base point))).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within ((decompressReturnGate base point).sp - 848#64) 848 a at here
    rw [sp] at here
    exact outside (.inl (nestedStack (width := 848) (by decide) here))
  have digest : ¬ (digestRegion (pointHashEntry base target (decompressReturnGate base point))).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within ((decompressReturnGate base point).readReg64 .x21) 32 a at here
    rw [out] at here
    exact outDigest here
  exact (nodeHash.footprint a own digest).trans (afterDecompressScratchFrame serial outside)

private theorem abiRegisters {before after : State}
    (abi : Crypto.ARM64.Imported.ModeledCPUABI before after) : AuthenticationRegisters before after := by
  refine ⟨abi.stack, ?_, ?_, ?_, ?_⟩
  · exact congrFun abi.nonvolatile ⟨2, by decide⟩
  · exact congrFun abi.nonvolatile ⟨3, by decide⟩
  · exact congrFun abi.nonvolatile ⟨4, by decide⟩
  · exact congrFun abi.nonvolatile ⟨5, by decide⟩

theorem afterPointHashFrame {base target s point node} {calls : Discv5.Hash.ARM64.CallWords}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
    {a : BitVec 64} (outside : ¬ AuthenticationWrites s a) :
    node.mem.cells a = s.mem.cells a := by
  rw [afterPointHashScratchFrame serial nodeHash (fun hit => outside hit.subset)
    (fun hit => outside (.inr (.inr (.inl hit))))]
  exact writeWord_outside _ _ _ (fun i hi same => outside (.inr (.inr (.inr ⟨i, hi, same⟩))))

theorem afterPointHashRegisters {base target s point node} {calls : Discv5.Hash.ARM64.CallWords}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node) :
    AuthenticationRegisters s node := by
  have regs := abiRegisters nodeHash.abi
  exact (afterDecompressRegisters serial).trans ⟨regs.sp, regs.scratch, regs.out, regs.wire, regs.table⟩

theorem afterSignatureRegisters {node signed} (copied : SignatureCopied node signed) :
    AuthenticationRegisters node signed :=
  ⟨copied.stack, copied.nonvolatile 20#5 (by decide) (by decide),
    copied.nonvolatile 21#5 (by decide) (by decide), copied.nonvolatile 22#5 (by decide) (by decide),
    copied.nonvolatile 23#5 (by decide) (by decide)⟩

theorem afterSignatureFrame {s node signed} (regs : AuthenticationRegisters s node)
    (copied : SignatureCopied node signed)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a) :
    signed.mem.cells a = node.mem.cells a := by
  rw [copied.memory, regs.scratch]
  apply writeBytes_outside
  rw [readBytes_length]
  intro here
  exact outside (.inr (withinLater (off := 8) (by decide) here))

theorem afterRebuildRegisters {base target signed rebuilt} (copied : ContentRebuilt base target signed rebuilt) :
    AuthenticationRegisters signed rebuilt :=
  ⟨copied.stack, copied.nonvolatile 20#5 (by decide) (by decide),
    copied.nonvolatile 21#5 (by decide) (by decide), copied.nonvolatile 22#5 (by decide) (by decide),
    copied.nonvolatile 23#5 (by decide) (by decide)⟩

theorem contentHeaderOutput (base : BitVec 64) (target : Callee → BitVec 64) (s : State) :
    (output (contentHeaderEntry base target s)).base = s.readReg64 .x20 + 72#64 := by
  simp (config := {decide := true}) [contentHeaderEntry, output, Reg.x0, Reg.x1, Reg.x2, Reg.lr]

theorem afterRebuildFrame {base target s signed rebuilt} (regs : AuthenticationRegisters s signed)
    (copied : ContentRebuilt base target signed rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target signed)).length ≤ 309)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a) :
    rebuilt.mem.cells a = signed.mem.cells a := by
  rw [copied.memory, contentHeaderOutput, regs.scratch]
  apply writeBytes_outside
  intro here
  exact outside (.inr (withinLater (off := 72) (by omega) here))

theorem afterContentHashRegisters {base target rebuilt ready} {calls : Discv5.Hash.ARM64.CallWords}
    (hash : Discv5.Hash.ARM64.SerialResult (target .hash) calls (contentHashEntry base target rebuilt) ready) :
    AuthenticationRegisters rebuilt ready := by
  have regs := abiRegisters hash.abi
  exact ⟨regs.sp, regs.scratch, regs.out, regs.wire, regs.table⟩

theorem afterContentHashFrame {base target s rebuilt ready} {calls : Discv5.Hash.ARM64.CallWords}
    (regs : AuthenticationRegisters s rebuilt)
    (hash : Discv5.Hash.ARM64.SerialResult (target .hash) calls (contentHashEntry base target rebuilt) ready)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a) :
    ready.mem.cells a = rebuilt.mem.cells a := by
  have own : ¬ (stackOwned (contentHashEntry base target rebuilt)).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within (rebuilt.sp - 848#64) 848 a at here
    rw [regs.sp] at here
    exact outside (.inl (nestedStack (width := 848) (by decide) here))
  have digest : ¬ (digestRegion (contentHashEntry base target rebuilt)).Contains a := by
    intro hit
    have here := regionWithin hit
    change Within (rebuilt.readReg64 .x20 + 440#64) 32 a at here
    rw [regs.scratch] at here
    exact outside (.inr (withinLater (off := 440) (by decide) here))
  exact hash.footprint a own digest

theorem afterVerifyFrame {base target s ready checked result}
    (regs : AuthenticationRegisters s ready)
    (checkedCall : Discv5.Imported.Secp256k1Verify.ARM64.Returned (verifyEntry base target ready) checked result)
    {a : BitVec 64} (outside : ¬ AuthenticationScratchWrites s a) :
    checked.mem.cells a = ready.mem.cells a := by
  apply checkedCall.frame
  · intro hit
    have here := regionWithin hit
    change Within (ready.sp - 1856#64) 1856 a at here
    rw [regs.sp] at here
    exact outside (.inl here)
  · right
    intro hit
    have here := regionWithin hit
    change Within (ready.readReg64 .x20 + 472#64) 8 a at here
    rw [regs.scratch] at here
    exact outside (.inr (withinLater (off := 472) (by decide) here))

structure AuthenticationIsolation (encoded table out : Region) (s : State) : Prop where
  inputBelow : ∀ a, encoded.Contains a ∨ table.Contains a →
    ¬ Within (s.sp - 1856#64) 1856 a
  inputScratch : ∀ a, encoded.Contains a ∨ table.Contains a →
    ¬ Within (s.readReg64 .x20) 480 a
  inputOut : ∀ a, encoded.Contains a ∨ table.Contains a → ¬ out.Contains a
  outputBelow : ∀ a, out.Contains a → ¬ Within (s.sp - 1856#64) 1856 a
  outputScratch : ∀ a, out.Contains a → ¬ Within (s.readReg64 .x20) 480 a
  scratchBelow : ∀ a, Within (s.readReg64 .x20) 480 a → ¬ Within (s.sp - 1856#64) 1856 a
  savedScratch : ∀ a, Within s.sp 112 a → ¬ Within (s.readReg64 .x20) 480 a
  savedOut : ∀ a, Within s.sp 112 a → ¬ out.Contains a

theorem AuthenticationIsolation.inputProtected {base target encoded table out stack s a}
    (loan : PairLoan base target encoded table out stack)
    (isolation : AuthenticationIsolation encoded table out s)
    (outReg : s.readReg64 .x21 = out.base)
    (input : encoded.Contains a ∨ table.Contains a) :
    ¬ AuthenticationWrites s a := by
  change ¬ (Within (s.sp - 1856#64) 1856 a ∨ Within (s.readReg64 .x20) 480 a ∨
    Within (s.readReg64 .x21) 32 a ∨ Within (s.readReg64 .x21 + 128#64) 8 a)
  rw [outReg]
  rintro (below | scratch | digest | count)
  · exact isolation.inputBelow a input below
  · exact isolation.inputScratch a input scratch
  · exact isolation.inputOut a input (sliceInRegion loan.outValid (off := 0) (n := 32)
      (Nat.le_trans (by decide) loan.outFit) (by simpa only [BitVec.add_zero] using digest))
  · exact isolation.inputOut a input (sliceInRegion loan.outValid (off := 128) (n := 8)
      (Nat.le_trans (by decide) loan.outFit) count)

theorem AuthenticationIsolation.savedProtected {base target encoded table out stack s a}
    (loan : PairLoan base target encoded table out stack)
    (isolation : AuthenticationIsolation encoded table out s)
    (outReg : s.readReg64 .x21 = out.base)
    (saved : Within s.sp 112 a) :
    ¬ AuthenticationWrites s a := by
  change ¬ (Within (s.sp - 1856#64) 1856 a ∨ Within (s.readReg64 .x20) 480 a ∨
    Within (s.readReg64 .x21) 32 a ∨ Within (s.readReg64 .x21 + 128#64) 8 a)
  rw [outReg]
  rintro (below | scratch | digest | count)
  · have first : Within (s.sp - 1856#64 + BitVec.ofNat 64 0) 1856 a := by
      simpa only [BitVec.add_zero] using below
    have last : Within (s.sp - 1856#64 + BitVec.ofNat 64 1856) 112 a := by
      simpa only [BitVec.sub_add_cancel] using saved
    exact differentSlices (Nat.le_refl 1856) (by decide) first last
  · exact isolation.savedScratch a saved scratch
  · exact isolation.savedOut a saved (sliceInRegion loan.outValid (off := 0) (n := 32)
      (Nat.le_trans (by decide) loan.outFit) (by simpa only [BitVec.add_zero] using digest))
  · exact isolation.savedOut a saved (sliceInRegion loan.outValid (off := 128) (n := 8)
      (Nat.le_trans (by decide) loan.outFit) count)

theorem AuthenticationIsolation.keyProtected {base target encoded table out stack s a}
    (loan : PairLoan base target encoded table out stack)
    (isolation : AuthenticationIsolation encoded table out s)
    (outReg : s.readReg64 .x21 = out.base)
    (key : Within (out.base + 32#64) 33 a) :
    ¬ AuthenticationWrites s a := by
  have atOut := sliceInRegion loan.outValid (off := 32) (n := 33)
    (Nat.le_trans (by decide) loan.outFit) key
  change ¬ (Within (s.sp - 1856#64) 1856 a ∨ Within (s.readReg64 .x20) 480 a ∨
    Within (s.readReg64 .x21) 32 a ∨ Within (s.readReg64 .x21 + 128#64) 8 a)
  rw [outReg]
  rintro (below | scratch | digest | count)
  · exact isolation.outputBelow a atOut below
  · exact isolation.outputScratch a atOut scratch
  · have first : Within (out.base + BitVec.ofNat 64 0) 32 a := by
      simpa only [BitVec.add_zero] using digest
    exact differentSlices (a := 0) (b := 32) (by decide) (by decide) first key
  · exact keyRegion_before out.base (off := 128) (by decide) (by decide) key count

theorem authenticationKeepsSignature {base target s signed rebuilt ready}
    {encoded table out : Region} {calls : Discv5.Hash.ARM64.CallWords}
    (isolation : AuthenticationIsolation encoded table out s)
    (signedRegs : AuthenticationRegisters s signed)
    (copy : ContentRebuilt base target signed rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target signed)).length ≤ 309)
    (hashed : Discv5.Hash.ARM64.SerialResult (target .hash) calls (contentHashEntry base target rebuilt) ready) :
    readBytes ready.mem (ready.readReg64 .x20 + 8#64) 64 =
      readBytes signed.mem (signed.readReg64 .x20 + 8#64) 64 := by
  have copyRegs := signedRegs.trans (afterRebuildRegisters copy)
  have afterHash := copyRegs.trans (afterContentHashRegisters hashed)
  rw [afterHash.scratch, signedRegs.scratch]
  apply List.ext_getElem
  · simp only [readBytes_length]
  · intro i hi _
    have lane : i < 64 := by simpa only [readBytes_length] using hi
    let a := s.readReg64 .x20 + 8#64 + BitVec.ofNat 64 i
    have sig : Within (s.readReg64 .x20 + BitVec.ofNat 64 8) 64 a := ⟨i, lane, rfl⟩
    have stack : ¬ Within (s.sp - 1856#64) 1856 a :=
      isolation.scratchBelow a (withinLater (by decide) sig)
    have keep := hashed.footprint a
      (fun hit => stack (nestedStack (width := 848) (by decide)
        (by
          have here := regionWithin hit
          change Within (rebuilt.sp - 848#64) 848 a at here
          rwa [copyRegs.sp] at here)))
      (fun hit => differentSlices (a := 8) (b := 440) (m := 32) (by decide) (by decide) sig (by
        have here := regionWithin hit
        change Within (rebuilt.readReg64 .x20 + 440#64) 32 a at here
        rwa [copyRegs.scratch] at here))
    have data : rebuilt.mem.cells a = signed.mem.cells a := by
      rw [copy.memory, contentHeaderOutput, signedRegs.scratch]
      apply writeBytes_outside
      exact differentSlices (a := 8) (b := 72) (Nat.le_refl 72) (by omega) sig
    simp only [copyByte _ _ _ _ lane, Memory.read8]
    change _ = _
    rw [keep.trans data]

end Discv5.ENRDecode.ARM64
