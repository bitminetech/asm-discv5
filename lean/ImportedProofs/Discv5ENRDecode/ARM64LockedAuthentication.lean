import ImportedProofs.Discv5ENRDecode.ARM64LockedVerification
import ImportedProofs.Discv5ENRDecode.ARM64LockedSequenceOutput

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Crypto.Baseline
open Discv5.Zero.ARM64 (Within)
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (encode)

theorem authenticationSignatureRow {s t : State} {table : Region}
    (regs : AuthenticationRegisters s t)
    (keep : ∀ a, Within s.sp 112 a → t.mem.cells a = s.mem.cells a)
    (row : s.mem.read64 (s.sp + 104#64) = table.base + 56#64) :
    t.mem.read64 (t.sp + 104#64) = table.base + 56#64 := by
  rw [regs.sp, ← row]
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i lane
  apply keep
  exact ⟨104 + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]⟩

theorem lockedAuthenticationInputs {base target encoded table out stack off wire rows returned s n}
    {point node signed rebuilt ready : State} {calls : Discv5.Hash.ARM64.CallWords}
    {record : Enr} {key : ByteArray}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (isolation : AuthenticationIsolation encoded table out s)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : acceptedPrefix wire rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (keyBytes : publishedKeyBytes s.mem out.base = key.data.toList)
    (serial : Discv5.Imported.Secp256k1Decompress.ARM64.SerialResult
      (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
    (signature : SignatureCopied node signed)
    (reconstruction : ContentRebuilt base target signed rebuilt)
    (contentHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (contentHashEntry base target rebuilt) ready) :
    ∃ content, encode record.content = .ok content ∧
      ((Discv5.Imported.Secp256k1Verify.reference
        (Discv5.Imported.Secp256k1Verify.ARM64.entryInput (verifyEntry base target ready)) = .checked true) ↔
        verifySignature key.data.toList (keccak256 content).toArray.toList record.signature.data.toList) := by
  have nodeRegs := afterPointHashRegisters serial nodeHash
  have signedRegs := nodeRegs.trans (afterSignatureRegisters signature)
  have rebuiltRegs := signedRegs.trans (afterRebuildRegisters reconstruction)
  have readyRegs := rebuiltRegs.trans (afterContentHashRegisters contentHash)
  have keepNode {a : BitVec 64} (h : ¬ AuthenticationWrites s a) :=
    afterPointHashFrame serial nodeHash h
  have keepSigned {a : BitVec 64} (h : ¬ AuthenticationWrites s a) :=
    (afterSignatureFrame nodeRegs signature (fun hit => h hit.subset)).trans (keepNode h)
  have nodeTable := auth.memory.authenticationTable.transport
    (fun a live => keepNode (isolation.inputProtected loan auth.outReg live))
  have signedTable := auth.memory.authenticationTable.transport
    (fun a live => keepSigned (isolation.inputProtected loan auth.outReg live))
  have nodeSlot := authenticationSignatureRow nodeRegs
    (fun a live => keepNode (isolation.savedProtected loan auth.outReg live)) auth.signatureRow
  have signedSlot := authenticationSignatureRow signedRegs
    (fun a live => keepSigned (isolation.savedProtected loan auth.outReg live)) auth.signatureRow
  have sig := nativeSignatureCopyBytes nodeTable parsed decoded shape
    (nodeRegs.wire.trans auth.wireReg) nodeSlot signature
  have tableReg := signedRegs.table.trans auth.tableReg
  have geometry := contentGeometry (base := base) (target := target) signedTable parsed shape
    (decodedRecordShape decoded).1 tableReg signedSlot
  have width := rebuiltContent_fits geometry (decodedRecordShape decoded).1
  have sigReady := authenticationKeepsSignature isolation signedRegs reconstruction width contentHash
  have sigExact : (Discv5.Copy.ARM64.readBytes ready.mem (ready.readReg64 .x20 + 8#64) 64).map UInt8.ofBitVec =
      record.signature.data.toList := by
    rw [sigReady]
    exact sig
  obtain ⟨content, encodedContent, digest⟩ := lockedContentDigest signedTable parsed decoded shape tableReg
    (signedRegs.wire.trans auth.wireReg) signedSlot reconstruction contentHash
  have compressed : publishedKeyBytes ready.mem (ready.readReg64 .x21) = key.data.toList := by
    rw [readyRegs.out, auth.outReg, ← keyBytes]
    apply publishedKeyBytes_congr
    intro a live
    have unchanged := isolation.keyProtected loan auth.outReg live
    exact (afterContentHashFrame rebuiltRegs contentHash (fun hit => unchanged hit.subset)).trans
      ((afterRebuildFrame signedRegs reconstruction width (fun hit => unchanged hit.subset)).trans (keepSigned unchanged))
  rw [signedRegs.scratch, ← readyRegs.scratch] at digest
  exact ⟨content, encodedContent, verifyEntryChecksSignature (base := base) (target := target) compressed sigExact digest⟩



theorem finishedAuthenticationBytes {base target encoded table out stack off wire rows returned s n}
    {point node signed rebuilt ready checked : State} {calls : Discv5.Hash.ARM64.CallWords}
    {record : Enr} {key : ByteArray} {xy : List UInt8}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (isolation : AuthenticationIsolation encoded table out s)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : acceptedPrefix wire rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (keyBytes : publishedKeyBytes s.mem out.base = key.data.toList)
    (accepted : decompressKey key.data.toList = some xy)
    (serial : Discv5.Imported.Secp256k1Decompress.ARM64.SerialResult
      (decompressEntry base target (requiredKeysGate base s)) point)
    (nodeHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
    (signature : SignatureCopied node signed)
    (reconstruction : ContentRebuilt base target signed rebuilt)
    (contentHash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (contentHashEntry base target rebuilt) ready)
    (verifier : Discv5.Imported.Secp256k1Verify.ARM64.Returned (verifyEntry base target ready) checked
      (Discv5.Imported.Secp256k1Verify.reference
        (Discv5.Imported.Secp256k1Verify.ARM64.entryInput (verifyEntry base target ready)))) :
    memoryBytes32 checked.mem out.base = (keccak256 ⟨xy.toArray⟩).map UInt8.toBitVec ∧
      publishedKeyBytes checked.mem out.base = key.data.toList ∧
      (∀ a, ¬ AuthenticationScratchWrites s a → ¬ Within out.base 32 a → checked.mem.cells a =
        (s.mem.write64 (out.base + 128#64) (s.readReg64 .x27)).cells a) := by
  have nodeRegs := afterPointHashRegisters serial nodeHash
  have signedRegs := nodeRegs.trans (afterSignatureRegisters signature)
  have rebuiltRegs := signedRegs.trans (afterRebuildRegisters reconstruction)
  have readyRegs := rebuiltRegs.trans (afterContentHashRegisters contentHash)
  have nodeTable := auth.memory.authenticationTable.transport
    (fun a live => afterPointHashFrame serial nodeHash (isolation.inputProtected loan auth.outReg live))
  have signedTable := nodeTable.transport
    (fun a live => afterSignatureFrame nodeRegs signature
      (fun hit => isolation.inputProtected loan auth.outReg live hit.subset))
  have signedSlot := authenticationSignatureRow signedRegs (fun a live => by
      have apart := isolation.savedProtected loan auth.outReg live
      exact (afterSignatureFrame nodeRegs signature (fun hit => apart hit.subset)).trans
        (afterPointHashFrame serial nodeHash apart)) auth.signatureRow
  have geometry := contentGeometry (base := base) (target := target) signedTable parsed shape
    (decodedRecordShape decoded).1 (signedRegs.table.trans auth.tableReg) signedSlot
  have width := rebuiltContent_fits geometry (decodedRecordShape decoded).1
  have tail {a : BitVec 64} (apart : ¬ AuthenticationScratchWrites s a) :
      checked.mem.cells a = node.mem.cells a :=
    (afterVerifyFrame readyRegs verifier apart).trans
      ((afterContentHashFrame rebuiltRegs contentHash apart).trans
        ((afterRebuildFrame signedRegs reconstruction width apart).trans
          (afterSignatureFrame nodeRegs signature apart)))
  have protectedOut (a : BitVec 64) (live : out.Contains a) : ¬ AuthenticationScratchWrites s a := by
    rintro (below | scratch)
    · exact isolation.outputBelow a live below
    · exact isolation.outputScratch a live scratch
  have physicalKey : publishedKeyBytes s.mem (s.readReg64 .x21) = key.data.toList := by
    rwa [auth.outReg]
  have digest := lockedPointDigest physicalKey serial accepted nodeHash
  rw [auth.outReg] at digest
  refine ⟨?_, ?_, ?_⟩
  · rw [← digest]
    apply Vector.ext
    intro i lane
    have inside : out.Contains (out.base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset out loan.outValid i (Nat.lt_of_lt_of_le lane (Nat.le_trans (by decide) loan.outFit))
    simp only [memoryBytes32, Vector.getElem_ofFn, Memory.read8, tail (protectedOut _ inside)]
  · rw [← keyBytes]
    apply publishedKeyBytes_congr
    intro a live
    have apart := isolation.keyProtected loan auth.outReg live
    exact (tail (fun hit => apart hit.subset)).trans (afterPointHashFrame serial nodeHash apart)
  · intro a outside notDigest
    have notDigestReg : ¬ Within (s.readReg64 .x21) 32 a := by rwa [auth.outReg]
    have writes := afterPointHashScratchFrame serial nodeHash outside notDigestReg
    rw [auth.outReg] at writes
    exact (tail outside).trans writes

def outcomeStatus : Outcome → BitVec 64
  | .bufferTooSmall => 1
  | .invalidRecord => 4
  | .checked _ => 0

theorem ParserContinuation.authenticationPairCount {base target encoded table out stack off wire returned s}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (auth : s.pc = base + 0x3c8) :
    (s.readReg64 .x27).toNat ≤ 128 := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : (0x3c8#64) ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n _ _ bound _ _ count _ input scratch mem scan =>
    rw [(scan.authentication loan auth input scratch count mem).pairCount]
    exact bound

def checkedPrefix (out : Region) (final : State) : Outcome → Prop
  | .checked r => memoryBytes32 final.mem out.base = r.nodeId.map UInt8.toBitVec ∧
      publishedKeyBytes final.mem out.base = r.publicKey.data.toList ∧
      final.mem.read64 (out.base + 72#64) = r.record.seq.toBitVec ∧
      final.mem.read64 (out.base + 128#64) = BitVec.ofNat 64 r.record.pairs.length
  | _ => True

theorem ParserContinuation.authenticationResult {base target encoded table out stack off wire returned s initial final}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (pc : s.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (isolation : AuthenticationIsolation encoded table out s)
    (finished : AuthenticationOutcome base target initial s final)
    {capacity : Nat} (enough : 10240 ≤ capacity) :
    AuthenticationReturn initial final (outcomeStatus (reference capacity wire)) ∧
      checkedPrefix out final (reference capacity wire) ∧
      (∀ a, ¬ AuthenticationWrites s a → final.mem.cells a = s.mem.cells a) := by
  cases finished with
  | missingKeys missing returned same =>
    change AuthenticationReturn initial final (outcomeStatus
      (referenceUsing (checkV4Using decompressKey verifySignature) capacity wire)) ∧
      checkedPrefix out final (referenceUsing (checkV4Using decompressKey verifySignature) capacity wire) ∧ _
    rw [cont.missingRequiredFields loan pc bounded missing capacity enough]
    exact ⟨returned, trivial, fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) same⟩
  | invalidPoint point required serial invalid returned same =>
    rw [cont.invalidPoint loan pc bounded required serial invalid enough]
    refine ⟨returned, trivial, fun a outside => ?_⟩
    rw [same]
    exact afterDecompressFrame serial outside
  | verified point node signed rebuilt ready checked calls required serial success nodeHash signature
      reconstruction contentHash verifier done finalMem =>
    obtain ⟨record, rows, key, parsed, shape, sigSize, seqValue, count, decoded, id, keyField, keySize, keyBytes⟩ :=
      cont.requiredFields loan pc bounded required
    obtain ⟨rows', n, parsed', _, auth⟩ := cont.authentication loan pc
    have sameRows := Except.ok.inj (parsed'.symm.trans parsed)
    subst rows'
    have countBound : record.pairs.length ≤ 128 := count ▸ cont.authenticationPairCount loan pc
    have physicalKey : publishedKeyBytes s.mem (s.readReg64 .x21) = key.data.toList := by
      rwa [auth.outReg]
    have isPoint := (decompressPointResult (base := base) (target := target) physicalKey serial).1
    have somePoint : ∃ xy, decompressKey key.data.toList = some xy := by
      cases h : decompressKey key.data.toList with
      | none => exact ((isPoint.mpr h) success).elim
      | some xy => exact ⟨xy, rfl⟩
    obtain ⟨xy, pointDecoded⟩ := somePoint
    obtain ⟨content, encodedContent, verification⟩ :=
      lockedAuthenticationInputs loan auth isolation parsed shape decoded keyBytes serial nodeHash
        signature reconstruction contentHash
    have bytes := finishedAuthenticationBytes loan auth isolation parsed shape decoded keyBytes pointDecoded
      serial nodeHash signature reconstruction contentHash verifier
    have frame (a : BitVec 64) (outside : ¬ AuthenticationWrites s a) :
        final.mem.cells a = s.mem.cells a := by
      have apart : ¬ Within out.base 32 a := by
        intro hit
        rw [← auth.outReg] at hit
        exact outside (.inr (.inr (.inl hit)))
      rw [finalMem, bytes.2.2 a (fun hit => outside hit.subset) apart]
      apply writeWord_outside
      intro j hi same
      rw [← auth.outReg] at same
      exact outside (.inr (.inr (.inr ⟨j, hi, same⟩)))
    unfold reference referenceUsing
    rw [if_neg (Nat.not_lt.mpr enough), decoded]
    let verdict := verifySignature key.data.toList (keccak256 content).toArray.toList record.signature.data.toList
    have status : checkV4 record =
        if !verdict then none else some {
          record
          publicKey := key
          nodeId := keccak256 ⟨xy.toArray⟩
          ipv4 := optionalField (EthLib.Networking.Enr.readAddress record EthLib.Networking.Enr.KEY_IP 4)
          udp4 := optionalField (EthLib.Networking.Enr.readPort record EthLib.Networking.Enr.KEY_UDP)
          ipv6 := optionalField (EthLib.Networking.Enr.readAddress record EthLib.Networking.Enr.KEY_IP6 16)
          udp6 := optionalField (EthLib.Networking.Enr.readPort record EthLib.Networking.Enr.KEY_UDP6)
        } := by
      unfold checkV4 checkV4Using
      simp only [sigSize, ne_eq, not_true_eq_false, Nat.not_lt.mpr countBound, decide_false, Bool.or_self,
        Bool.false_eq_true, if_false, id, keyField, keySize, bind, Option.bind, pointDecoded, encodedContent,
        Except.toOption, verdict]
    change AuthenticationReturn initial final (outcomeStatus
      (match checkV4 record with | none => .invalidRecord | some r => .checked r)) ∧
      checkedPrefix out final (match checkV4 record with | none => .invalidRecord | some r => .checked r) ∧ _
    rw [status]
    cases success : verdict
    · have reject : ¬ (Discv5.Imported.Secp256k1Verify.reference
          (Discv5.Imported.Secp256k1Verify.ARM64.entryInput (verifyEntry base target ready)) = .checked true) := by
        intro accepted
        have contradicted : verdict = true := verification.mp accepted
        rw [success] at contradicted
        contradiction
      rw [if_neg reject] at done
      exact ⟨done, trivial, frame⟩
    · rw [if_pos (verification.mpr success)] at done
      obtain ⟨seqRows, seqParsed, sequence⟩ := cont.sequenceOutput loan pc
      have seqRowsEq := Except.ok.inj (seqParsed.symm.trans parsed)
      subst seqRows
      have numbers := finishedPublishedNumbers (s := s) (final := checked) loan.outValid
        (Nat.le_trans (by decide) loan.outFit) sequence count.symm (fun a belongs notDigest =>
          bytes.2.2 a (fun hit => hit.elim (isolation.outputBelow a belongs) (isolation.outputScratch a belongs)) notDigest)
      have seqBits : record.seq.toBitVec = BitVec.ofNat 64 (tableSequenceNumber wire rows) :=
        congrArg UInt64.toBitVec seqValue
      refine ⟨done, ?_, frame⟩
      simpa only [Bool.not_true, Bool.false_eq_true, if_false, checkedPrefix, finalMem] using (show _ ∧ _ ∧ _ ∧ _ from ⟨bytes.1, bytes.2.1, numbers.1.trans seqBits.symm, numbers.2⟩)

theorem ParserContinuation.authenticationStatus {base target encoded table out stack off wire returned s initial final}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (pc : s.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (isolation : AuthenticationIsolation encoded table out s)
    (finished : AuthenticationOutcome base target initial s final)
    {capacity : Nat} (enough : 10240 ≤ capacity) :
    AuthenticationReturn initial final (outcomeStatus (reference capacity wire)) :=
  (cont.authenticationResult loan pc bounded isolation finished enough).1

end Discv5.ENRDecode.ARM64
