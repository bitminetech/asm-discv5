import ImportedProofs.Discv5ENRDecode.ARM64DigestCalls
import ImportedProofs.Discv5ENRDecode.ARM64SignatureCopy
import ImportedProofs.Discv5ENRDecode.ARM64ContentCopy

namespace Discv5.ENRDecode.ARM64

open Arm64 Image

abbrev SignatureCopyGrants (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop :=
  s.spAligned = true ∧ s.mem.canRead (s.sp + 104#64) 8 = true ∧
  s.mem.canRead (s.mem.read64 (s.sp + 104#64) + 8#64) 8 = true ∧
  Discv5.Copy.ARM64.Cursor (target .copy) ((signatureCopyEntry base target s).readReg64 .lr)
    (signatureCopyEntry base target s) 64

open Discv5.RLPHeader.ARM64 (output)

abbrev ContentCopyGrants (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop :=
  (program base target).CodeLoaded s.mem ∧
  s.spAligned = true ∧ s.mem.canRead (s.sp + 104#64) 8 = true ∧
  s.mem.canRead (s.mem.read64 (s.sp + 104#64) + 8#64) 8 = true ∧
  s.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true ∧
  s.mem.canRead (s.readReg64 .x23 + 16#64) 8 = true ∧
  Discv5.RLPHeader.ARM64.Entry (contentHeaderEntry base target s) ∧
  ContentCopyRegion base target (contentHeaderEntry base target s)

structure SignatureCopied (before after : State) : Prop where
  pc : after.pc = before.pc + 24
  live : after.status = .Running
  stack : after.sp = before.sp
  memory : after.mem = before.mem.writeBytes (before.readReg64 .x20 + 8)
    (Discv5.Copy.ARM64.readBytes before.mem
      (before.readReg64 .x22 + before.mem.read64 (before.mem.read64 (before.sp + 104#64) + 8#64)) 64)
  nonvolatile : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
    after.readReg64 (.gpr r) = before.readReg64 (.gpr r)

structure ContentRebuilt (base : BitVec 64) (target : Callee → BitVec 64) (before after : State) : Prop where
  pc : after.pc = base + 0x450
  live : after.status = .Running
  stack : after.sp = before.sp
  memory : after.mem = before.mem.writeBytes (output (contentHeaderEntry base target before)).base
    (rebuiltContent (contentHeaderEntry base target before))
  cursor : after.readReg64 .x0 = (output (contentHeaderEntry base target before)).base +
    BitVec.ofNat 64 (rebuiltContent (contentHeaderEntry base target before)).length
  nonvolatile : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
    after.readReg64 (.gpr r) = before.readReg64 (.gpr r)

theorem copySignatureAndRebuild {base target s} {signatureImm headerImm contentImm : BitVec 26}
    (pc : s.pc = base + 0x400) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (signatureDisp : target .copy - (base + 0x414) = signatureImm.signExtend 64 <<< 2)
    (headerDisp : target .rlpHeader - (base + 0x440) = headerImm.signExtend 64 <<< 2)
    (contentDisp : target .copy - (base + 0x44c) = contentImm.signExtend 64 <<< 2)
    (signature : SignatureCopyGrants base target s)
    (content : ∀ t, SignatureCopied s t → ContentCopyGrants base target t) :
    ∃ t u, Steps (program base target) s u ∧ SignatureCopied s t ∧ ContentRebuilt base target t u := by
  obtain ⟨aligned, slot, read, resources⟩ := signature
  obtain ⟨t, copied, tPC, tLive, tSP, tMem, tSaved⟩ :=
    copySignature pc live loaded signatureDisp aligned slot read resources
  have signatureResult : SignatureCopied s t :=
    ⟨by rw [pc, tPC, BitVec.add_assoc]; rfl, tLive, tSP, tMem, tSaved⟩
  obtain ⟨tLoaded, tAlign, tSlot, tSignature, rootOffset, rootLength, header, regions⟩ :=
    content t signatureResult
  obtain ⟨u, path, uPC, uLive, uSP, uMem, uCursor, uSaved⟩ :=
    rebuildContent tPC tLive tLoaded headerDisp contentDisp tAlign tSlot tSignature
      rootOffset rootLength header regions
  exact ⟨t, u, appendSteps copied path, signatureResult, ⟨uPC, uLive, uSP, uMem, uCursor, uSaved⟩⟩

theorem hashAuthenticationInputs {base target s} {copy sha keccak : BitVec 64}
    {calls : Discv5.Hash.ARM64.CallWords}
    {pointImm signatureImm headerImm copyImm contentImm : BitVec 26}
    (pc : s.pc = base + 0x3ec) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (pointDisp : target .hash - (base + 0x3fc) = pointImm.signExtend 64 <<< 2)
    (signatureDisp : target .copy - (base + 0x414) = signatureImm.signExtend 64 <<< 2)
    (headerDisp : target .rlpHeader - (base + 0x440) = headerImm.signExtend 64 <<< 2)
    (copyDisp : target .copy - (base + 0x44c) = copyImm.signExtend 64 <<< 2)
    (contentDisp : target .hash - (base + 0x464) = contentImm.signExtend 64 <<< 2)
    (pointHash : HashCallGrants (target .hash) copy sha keccak calls (pointHashEntry base target s))
    (signature : ∀ t, PublishedHash (target .hash) calls
      (pointHashEntry base target s) t →
      (program base target).CodeLoaded t.mem ∧ SignatureCopyGrants base target t)
    (content : ∀ t u, PublishedHash (target .hash) calls
      (pointHashEntry base target s) t → SignatureCopied t u → ContentCopyGrants base target u)
    (contentHash : ∀ point t u, PublishedHash (target .hash) calls
      (pointHashEntry base target s) point → SignatureCopied point t → ContentRebuilt base target t u →
      (program base target).CodeLoaded u.mem ∧
      HashCallGrants (target .hash) copy sha keccak calls (contentHashEntry base target u))
    (fpcr : BitVec 32) :
    ∃ point sig content hashed, Steps (program base target) s hashed ∧
      hashed.pc = base + 0x468 ∧
      PublishedHash (target .hash) calls (pointHashEntry base target s) point ∧
      SignatureCopied point sig ∧ ContentRebuilt base target sig content ∧
      PublishedHash (target .hash) calls (contentHashEntry base target content) hashed := by
  obtain ⟨point, pointPath, pointPC, pointResult⟩ := runPointHash pc live loaded pointDisp pointHash fpcr
  obtain ⟨pointCode, sigGrants⟩ := signature point pointResult
  obtain ⟨sig, input, copyPath, sigResult, copyResult⟩ :=
    copySignatureAndRebuild pointPC pointResult.serial.running pointCode signatureDisp headerDisp copyDisp
      sigGrants (content point · pointResult)
  obtain ⟨code, hashEntry⟩ := contentHash point sig input pointResult sigResult copyResult
  obtain ⟨hashed, hashPath, hashPC, hashResult⟩ :=
    runContentHash copyResult.pc copyResult.live code contentDisp hashEntry fpcr
  exact ⟨point, sig, input, hashed, appendSteps pointPath (appendSteps copyPath hashPath), hashPC,
    pointResult, sigResult, copyResult, hashResult⟩

end Discv5.ENRDecode.ARM64
