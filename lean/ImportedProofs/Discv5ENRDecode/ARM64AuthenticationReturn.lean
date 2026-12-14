import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationStart
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationDigest
import ImportedProofs.Discv5ENRDecode.ARM64VerifyEntry

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Discv5.Imported.Secp256k1Verify (reference)
open Discv5.Imported.Secp256k1Verify.ARM64 (Entry CurveConstants Returned entryInput images instructionBound stack output input signature linked hash)

structure SavedReturnFrame (initial s : State) : Prop where
  stack : s.sp = frameBase initial
  aligned : s.spAligned = true
  readable : ∀ i, i + 8 ≤ 96 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true
  bytes : ∀ i < 96, s.mem.read8 (s.sp + BitVec.ofNat 64 i) =
    (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
      (frameBase initial + BitVec.ofNat 64 i)

structure AuthenticationReturn (initial out : State) (result : BitVec 64) : Prop where
  pc : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  running : out.status = .Running
  status : out.readReg64 .x0 = result
  registers : ∀ i < 6, out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 =
    initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 ∧
      out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 =
        initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2

theorem returnUnauthenticated {base target initial s}
    (pc : s.pc = base + 0x494) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (frame : SavedReturnFrame initial s) :
    ∃ out, Steps (program base target) s out ∧ AuthenticationReturn initial out 4 ∧ out.mem = s.mem := by
  obtain ⟨out, steps, ret, sp, running, result, mem, saved⟩ :=
    returnSavedFrame pc live loaded frame.stack frame.aligned frame.readable frame.bytes
  exact ⟨out, steps, ⟨ret, sp, running, result.trans status, saved⟩, mem⟩

structure VerifyCallGrants (base : BitVec 64) (target : Callee → BitVec 64) (initial s : State) : Prop where
  loaded : (program base target).CodeLoaded s.mem
  continuation : ∀ r, (images (target .verify) r).fetch (base + 0x47c) = none
  validPermission : s.mem.allPerm (fun p => p.r) (s.readReg64 .x20 + 472#64) 8 = true
  resources : let e := verifyEntry base target s
    ∃ (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop),
      (∀ a, known a → e.mem.isLazyFree a = false) ∧
      (∀ a, ¬ (stack e).Contains a → ¬ (output e).Contains a → paint a = false) ∧
      Entry (e.setMem (eagerOn paint e.mem)) ∧ CurveConstants (e.setMem (eagerOn paint e.mem))
  saved : SavedReturnFrame initial s
  stackApart : ∀ i < 96, ¬ (stack (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i)
  outputApart : ∀ i < 96, ¬ (output (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i)

private theorem verifySignatureOperands {call : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (unpainted : ∀ a, ¬ (stack call).Contains a → ¬ (output call).Contains a → paint a = false)
    (entry : Entry (call.setMem (eagerOn paint call.mem))) :
    VerifySignatureOperands (call.setMem (eagerOn paint call.mem)) paint known ∧
      availableSpan paint known (call.readReg64 .x1) 32 := by
  let staged := call.setMem (eagerOn paint call.mem)
  have span (region : Crypto.Baseline.Region) (valid : region.Valid)
      (outsideStack : (stack staged).Disjoint region) (outsideOutput : (output staged).Disjoint region) :
      availableSpan paint known region.base region.bytes := by
    intro i small marked
    have inside := caller_region_contains_offset _ valid i small
    have clear := unpainted _ (fun hs => outsideStack _ ⟨hs, inside⟩)
      (fun ho => outsideOutput _ ⟨ho, inside⟩)
    rw [clear] at marked
    contradiction
  exact ⟨⟨span (input staged) entry.inputGrant.valid entry.stackInput entry.outputInput,
    span (linked staged) entry.imageGrant.valid entry.stackCode entry.outputCode,
    span (signature staged) entry.signatureGrant.valid entry.stackSignature entry.outputSignature⟩,
    span (hash staged) entry.hashGrant.valid entry.stackHash entry.outputHash⟩

theorem returnAuthenticatedResult {base target initial s} {imm : BitVec 26}
    (pc : s.pc = base + 0x468) (live : s.status = .Running)
    (disp : target .verify - (base + 0x478) = imm.signExtend 64 <<< 2)
    (grants : VerifyCallGrants base target initial s) :
    let call := verifyEntry base target s
    let answer := reference (entryInput call)
    ∃ out, ∃ events : List InstructionObservation, ∃ checked,
      Steps (program base target) s out ∧
      LinkedExecution (images (target .verify)) call events checked ∧
      events.length ≤ instructionBound ∧ Returned call checked answer ∧
      (∀ event ∈ events, event.pc ≠ base + 0x47c) ∧
      AuthenticationReturn initial out (if answer = .checked true then 0 else 4) ∧
      out.mem = checked.mem := by
  let e := verifyEntry base target s
  have atCall : e.pc = target .verify := rfl
  have linkAddr : e.readReg64 .lr = base + 0x47c := by simp [e, verifyEntry, Reg.lr]
  have verdictAddr : e.readReg64 .x3 = s.readReg64 .x20 + 472#64 := by
    simp (config := {decide := true}) [e, verifyEntry, Reg.lr, Reg.x3]
  have verdictPerm : e.mem.allPerm (fun p => p.r) (e.readReg64 .x3) 8 = true := by
    rw [verdictAddr]
    exact grants.validPermission
  obtain ⟨paint, known, clean, unpainted, entry, curve⟩ := grants.resources
  obtain ⟨operands, digest⟩ := verifySignatureOperands unpainted entry
  obtain ⟨events, v, steps, linked, bound, result, first, verdictRead⟩ :=
    runLinkedVerifyReplay (base := base) (target := target) atCall paint known clean unpainted verdictPerm
      entry curve operands digest
      (by rw [atCall, linkAddr]; exact grants.continuation)
  obtain ⟨out, trace, checked, path, linked, bound, result, first, ret, sp, running, mem, status, regs⟩ :=
    verifyAndReturn pc live grants.loaded disp ⟨events, v, steps, linked, bound, result, first, verdictRead⟩
      grants.saved.stack grants.saved.aligned grants.saved.readable grants.saved.bytes grants.stackApart grants.outputApart
  exact ⟨out, trace, checked, path, linked, bound, result, first, ⟨ret, sp, running, status, regs⟩, mem⟩

open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)

inductive AuthenticationOutcome (base : BitVec 64) (target : Callee → BitVec 64) (initial s : State) :
    State → Prop where
  | missingKeys (out : State) :
      s.readReg64 .x28 ≠ 3 →
      AuthenticationReturn initial out 4 → out.mem = s.mem →
      AuthenticationOutcome base target initial s out
  | invalidPoint (out point : State) :
      s.readReg64 .x28 = 3 →
      SerialResult (decompressEntry base target (requiredKeysGate base s)) point → point.readReg64 .x0 ≠ 0 →
      AuthenticationReturn initial out 4 → out.mem = point.mem →
      AuthenticationOutcome base target initial s out
  | verified (out point node signed rebuilt ready checked : State) (calls : Discv5.Hash.ARM64.CallWords) :
      s.readReg64 .x28 = 3 →
      SerialResult (decompressEntry base target (requiredKeysGate base s)) point → point.readReg64 .x0 = 0 →
      Discv5.Hash.ARM64.SerialResult (target .hash) calls
        (pointHashEntry base target (decompressReturnGate base point)) node →
      SignatureCopied node signed →
      ContentRebuilt base target signed rebuilt →
      Discv5.Hash.ARM64.SerialResult (target .hash) calls (contentHashEntry base target rebuilt) ready →
      Returned (verifyEntry base target ready) checked (reference (entryInput (verifyEntry base target ready))) →
      AuthenticationReturn initial out
        (if reference (entryInput (verifyEntry base target ready)) = .checked true then 0 else 4) →
      out.mem = checked.mem →
      AuthenticationOutcome base target initial s out

structure DigestCallGrants (base : BitVec 64) (target : Callee → BitVec 64)
    (copy sha keccak : BitVec 64) (calls : Discv5.Hash.ARM64.CallWords) (s : State) : Prop where
  pointHash : HashCallGrants (target .hash) copy sha keccak calls (pointHashEntry base target s)
  signature : ∀ t, PublishedHash (target .hash) calls
    (pointHashEntry base target s) t →
    (program base target).CodeLoaded t.mem ∧ SignatureCopyGrants base target t
  content : ∀ t u, PublishedHash (target .hash) calls
    (pointHashEntry base target s) t → SignatureCopied t u → ContentCopyGrants base target u
  contentHash : ∀ point t u, PublishedHash (target .hash) calls
    (pointHashEntry base target s) point → SignatureCopied point t → ContentRebuilt base target t u →
    (program base target).CodeLoaded u.mem ∧
    HashCallGrants (target .hash) copy sha keccak calls (contentHashEntry base target u)

theorem authenticateParsedRecord {base target encoded table out stack off wire rows returned initial s n}
    {copy sha keccak : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords}
    {decompressImm pointImm signatureImm headerImm copyImm contentImm verifyImm : BitVec 26}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (decompressDisp : target .decompress - (base + 0x3dc) = decompressImm.signExtend 64 <<< 2)
    (pointDisp : target .hash - (base + 0x3fc) = pointImm.signExtend 64 <<< 2)
    (signatureDisp : target .copy - (base + 0x414) = signatureImm.signExtend 64 <<< 2)
    (headerDisp : target .rlpHeader - (base + 0x440) = headerImm.signExtend 64 <<< 2)
    (copyDisp : target .copy - (base + 0x44c) = copyImm.signExtend 64 <<< 2)
    (contentDisp : target .hash - (base + 0x464) = contentImm.signExtend 64 <<< 2)
    (verifyDisp : target .verify - (base + 0x478) = verifyImm.signExtend 64 <<< 2)
    (decompress : s.readReg64 .x28 = 3 → DecompressCallGrants
      (decompressEntry base target (requiredKeysGate base s)))
    (missing : s.readReg64 .x28 ≠ 3 → SavedReturnFrame initial (requiredKeysGate base s))
    (badPoint : ∀ point, SerialResult (decompressEntry base target (requiredKeysGate base s)) point →
      point.readReg64 .x0 ≠ 0 → SavedReturnFrame initial (decompressReturnGate base point))
    (digest : ∀ point, SerialResult (decompressEntry base target (requiredKeysGate base s)) point →
      s.readReg64 .x28 = 3 →
      (∀ a, point.mem.perm a = s.mem.perm a) →
      point.readReg64 .x0 = 0 →
      (∀ i < 64, point.mem.isLazyFree
        ((decompressEntry base target (requiredKeysGate base s)).readReg64 .x1 + BitVec.ofNat 64 i) = false) →
      DigestCallGrants base target copy sha keccak calls (decompressReturnGate base point))
    (verify : ∀ point node signed hashed ready,
      SerialResult (decompressEntry base target (requiredKeysGate base s)) point →
      s.readReg64 .x28 = 3 →
      (∀ a, point.mem.perm a = s.mem.perm a) →
      point.readReg64 .x0 = 0 →
      PublishedHash (target .hash) calls
        (pointHashEntry base target (decompressReturnGate base point)) node →
      SignatureCopied node signed → ContentRebuilt base target signed hashed →
      PublishedHash (target .hash) calls (contentHashEntry base target hashed) ready →
      VerifyCallGrants base target initial ready)
    (fpcr : BitVec 32) :
    ∃ result, Steps (program base target) s result ∧ AuthenticationOutcome base target initial s result := by
  rcases runAuthenticationStart loan auth decompressDisp decompress with
    ⟨absent, ran, pc⟩ | ⟨present, _, point, serial, permissions, published, _, _, ran, code, pc⟩
  · obtain ⟨result, tail, returned, mem⟩ :=
      returnUnauthenticated pc auth.running auth.memory.caller auth.code (missing absent)
    exact ⟨result, appendSteps ran tail, .missingKeys result absent returned mem⟩
  by_cases valid : point.readReg64 .x0 = 0
  · have start : (decompressReturnGate base point).pc = base + 0x3ec := by rw [pc, if_pos valid]
    have grants := digest point serial present permissions valid (published valid)
    obtain ⟨node, signed, hashed, ready, path, verifyPC, nodeHash, signature, rebuilt, hashResult⟩ :=
      hashAuthenticationInputs start serial.running code pointDisp signatureDisp headerDisp copyDisp contentDisp
        grants.pointHash grants.signature grants.content grants.contentHash fpcr
    obtain ⟨result, _, checked, tail, _, _, verification, _, returned, mem⟩ :=
      returnAuthenticatedResult verifyPC hashResult.serial.running verifyDisp (verify point node signed hashed ready serial present permissions valid nodeHash signature rebuilt hashResult)
    exact ⟨result, appendSteps ran (appendSteps path tail),
      .verified result point node signed hashed ready checked calls present serial valid nodeHash.serial signature
        rebuilt hashResult.serial verification returned mem⟩
  · have start : (decompressReturnGate base point).pc = base + 0x494 := by rw [pc, if_neg valid]
    have status : (decompressReturnGate base point).readReg64 .x0 = 4 := by
      simp [decompressReturnGate, Reg.x0]
    obtain ⟨result, tail, returned, mem⟩ :=
      returnUnauthenticated start serial.running code status (badPoint point serial valid)
    exact ⟨result, appendSteps ran tail, .invalidPoint result point present serial valid returned mem⟩

end Discv5.ENRDecode.ARM64
