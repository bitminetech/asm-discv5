import ImportedProofs.Discv5ENRDecode.ARM64VerifyDecisionAccess
import ImportedProofs.Secp256k1Verify.ARM64.Serial
import ImportedProofs.Secp256k1Verify.ARM64.RejectAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 16384

private theorem output_store (before : State) (i : Nat) (fits : i < 8) :
    before.readReg64 .x22 + BitVec.ofNat 64 i ∈
      (observationAccesses (instructionObservation (.str .X64 .x23 (.Offset .x22 0)) before)).writes := by
  simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode, accessBytes,
    MemWidth.bytes]
  exact ⟨i, fits, rfl⟩

private theorem publication_written {s before result : State} {front tail : List InstructionObservation}
    (dest : before.readReg64 .x22 = s.readReg64 .x3)
    (part : PublishedTrace before result tail) (i : Nat) (fits : i < 8) :
    ∃ event ∈ front ++ tail, s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  obtain ⟨_, _, _, rfl⟩ := part
  let store := instructionObservation (.str .X64 .x23 (.Offset .x22 0)) before
  refine ⟨store, ?_, ?_⟩
  · apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_cons_self
  · rw [← dest]
    exact output_store before i fits

theorem publishedVerdict_written {s entry result : State} {events : List InstructionObservation}
    (part : VerdictTrace s entry result events) (i : Nat) (fits : i < 8) :
    ∃ event ∈ events, s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  obtain ⟨before, decisions, publication, _, _, _, _, dest, output, rfl⟩ := part
  exact publication_written dest output i fits

theorem acceptedVerdict_written {s result : State} {point : Discv5.Imported.Secp256k1LiftX.ProjectivePoint}
    {events : List InstructionObservation} (part : AcceptedRun s result point events)
    (i : Nat) (fits : i < 8) :
    ∃ event ∈ events, s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, verdict, rfl⟩ := part
  obtain ⟨event, present, writes⟩ := publishedVerdict_written verdict i fits
  exact ⟨event, List.mem_append_right _ present, writes⟩

open Discv5.Imported.Secp256k1Verify
open Discv5.Imported.Secp256k1LiftX (liftX ProjectivePoint)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private theorem rejectedVerdict {s : State} {point : ProjectivePoint}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (h : Entry s) (ops : VerifySignatureOperands s paint known)
    (key : liftX (inputTag s) (inputX s) = some point)
    (invalid : signatureAllowed (inputR s) (inputS s) = false) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120067 ∧
      Returned s out (.checked false) ∧
      ReplayReady paint known (events.map observationAccesses) ∧
      ∀ i < 8, ∃ event ∈ events,
        s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  have finish {events : List InstructionObservation} {out before : State} {front tail}
      (run : LinkedExecution (images s.pc) s events out) (bound : events.length ≤ 120067)
      (pc : out.pc = s.readReg64 .lr) (live : out.status = .Running)
      (sp : out.sp = s.sp) (status : out.readReg64 .x0 = 0#64)
      (word : out.mem.read64 (s.readReg64 .x3) = 0#64)
      (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val))
      (frame : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p)
      (access : VerifySignatureAccess s front paint known)
      (atSp : before.sp = s.sp - 928#64)
      (dest : before.readReg64 .x22 = s.readReg64 .x3)
      (publish : PublishedTrace before out tail) (parts : events = front ++ tail) :
      ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120067 ∧
        Returned s out (.checked false) ∧
      ReplayReady paint known (events.map observationAccesses) ∧
        ∀ i < 8, ∃ event ∈ events,
          s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
    refine ⟨events, out, run, bound, ⟨pc, live, sp, status, saved, word, ?_⟩, parts.symm ▸ verifyPublishAccess h access atSp publish, ?_⟩
    · intro p hs hp
      exact frame p hs (hp.resolve_left (by decide))
    · intro i fits
      rw [parts]
      exact publication_written dest publish i fits
  by_cases zr : inputR s = 0
  · obtain ⟨events, out, run, cost, pc, live, sp, status, word, saved, frame,
      _, _, _, shape, _, atSp, _, dest, publish, parts⟩ := h.reject_zero_r key zr
    exact finish run (by omega) pc live sp status word saved frame (verifyZeroRAccess h ops shape) atSp dest publish parts
  by_cases hr : order ≤ inputR s
  · obtain ⟨events, out, run, cost, pc, live, sp, status, word, saved, frame,
      _, _, _, shape, _, atSp, _, dest, publish, parts⟩ := h.reject_range_r key hr
    exact finish run (by omega) pc live sp status word saved frame (verifyRangeRAccess h ops shape) atSp dest publish parts
  have positive : 0 < inputR s := by omega
  have range : inputR s < order := by omega
  by_cases zs : inputS s = 0
  · obtain ⟨events, out, run, cost, pc, live, sp, status, word, saved, frame,
      _, _, _, shape, _, atSp, _, dest, publish, parts⟩ := h.reject_zero_s key positive range zs
    exact finish run (by omega) pc live sp status word saved frame (verifyZeroSAccess h ops shape) atSp dest publish parts
  have bad : halfOrder < inputS s := by
    by_contra! le
    have l : halfOrder < order := by decide +kernel
    have admitted := (signatureAllowed_iff _ _).mpr ⟨positive, range, Nat.pos_of_ne_zero zs, le.trans_lt l, le⟩
    rw [invalid] at admitted
    contradiction
  obtain ⟨events, out, run, cost, pc, live, sp, status, word, saved, frame,
    _, _, _, shape, _, atSp, _, dest, publish, parts⟩ := h.reject_range_s key positive range bad
  exact finish run cost pc live sp status word saved frame (verifyRangeSAccess h ops shape) atSp dest publish parts

private theorem admittedVerdict {s : State} {point : ProjectivePoint}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (curve : CurveConstants s) (ops : VerifySignatureOperands s paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32)
    (key : liftX (inputTag s) (inputX s) = some point)
    (valid : signatureAllowed (inputR s) (inputS s) = true) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ instructionBound ∧
      Returned s out (.checked (expectedCheck s point)) ∧ ReplayReady paint known (events.map observationAccesses) ∧
      ∀ i < 8, ∃ event ∈ events, s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  obtain ⟨first, staged, a, setup, firstCost⟩ := verifyScalarPrefix entry ops digest key valid
  obtain ⟨products, b, productRun, productCost, multiplied, productShape⟩ :=
    entry.pointProducts setup.run setup.prepared setup.computed key curve
  obtain ⟨sum, c, sumRun, sumCost, summed, sumShape⟩ := entry.pointSum productRun multiplied key curve
  have positive := ((signatureAllowed_iff _ _).mp valid).1
  obtain ⟨affine, d, affineRun, affineCost, normalized, affineShape⟩ :=
    entry.pointNormalize sumRun summed positive curve
  obtain ⟨tail, out, run, tailCost, returned, verdict⟩ := entry.publishVerdict affineRun normalized
  let afterProducts := first ++ products
  let afterSum := afterProducts ++ sum
  let afterAffine := afterSum ++ affine
  let productKnown := replayWritten known (afterProducts.map observationAccesses)
  let sumKnown := replayWritten known (afterSum.map observationAccesses)
  let affineKnown := replayWritten known (afterAffine.map observationAccesses)
  obtain ⟨productReady, generator, publicKey⟩ := verifyProductsReady setup productShape ops.image
  have generatorAt : availableSpan paint productKnown (b.sp + 192#64) 96 := by
    rw [multiplied.stack]
    change availableSpan paint (replayWritten known ((first ++ products).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact generator
  have publicKeyAt : availableSpan paint productKnown (b.sp + 288#64) 96 := by
    rw [multiplied.stack]
    change availableSpan paint (replayWritten known ((first ++ products).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact publicKey
  have productsAccess : VerifySignatureAccess s afterProducts paint known := setup.ready.append productReady
  have table := availableSpan_slice ops.image 0x1248 72 (by decide)
  have field := availableSpan_slice ops.image 0x1248 40 (by decide)
  have constant := availableSpan_slice ops.image 0x1358 32 (by decide)
  obtain ⟨sumReady, sumWritten⟩ := verifySumReady sumShape multiplied.pc paint productKnown generatorAt publicKeyAt
    (availableSpan_after field _) (availableSpan_after constant _)
  have sumAccess : VerifySignatureAccess s afterSum paint known := productsAccess.append sumReady
  have sumAt : availableSpan paint sumKnown (c.sp + 384#64) 96 := by
    rw [summed.stack, ← multiplied.stack]
    change availableSpan paint (replayWritten known ((afterProducts ++ sum).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact sumWritten
  have exponent := availableSpan_slice ops.image 0x1398 32 (by decide)
  obtain ⟨affineReady, affineWritten⟩ := verifyNormalizeReady affineShape summed.pc paint sumKnown sumAt
    (availableSpan_after table _) (availableSpan_after exponent _)
  have affineAccess : VerifySignatureAccess s afterAffine paint known := sumAccess.append affineReady
  have x : availableSpan paint affineKnown (d.sp + 480#64) 32 := by
    rw [normalized.stack, ← summed.stack]
    change availableSpan paint (replayWritten known ((afterSum ++ affine).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact affineWritten
  have signature : availableSpan paint affineKnown (d.sp + 544#64) 32 := by
    rw [normalized.stack]
    intro i small marked
    exact knownFromEarlier (fun event member => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ member))) (setup.signatureR i small marked)
  have orderAt : availableSpan paint affineKnown (d.readReg64 .x26) 32 := by
    rw [normalized.orderRecord]
    exact availableSpan_after (availableSpan_slice ops.image orderRecordOffset 32 (by decide)) _
  have ready : ReplayReady paint known ((afterAffine ++ tail).map observationAccesses) := by
    obtain ⟨before, decisions, publication, shape, _, sp, _, _, published, rfl⟩ := verdict
    rw [← List.append_assoc]
    exact verifyPublishAccess entry (affineAccess.append (verifyDecisionReady shape paint affineKnown x signature orderAt))
      sp published
  refine ⟨afterAffine ++ tail, out, run, ?_, returned, ready, ?_⟩
  · change ((((first ++ products) ++ sum) ++ affine) ++ tail).length ≤ instructionBound
    simp only [List.length_append, instructionBound, productCost, sumCost, tailCost]
    omega
  · intro i small
    obtain ⟨event, member, write⟩ := publishedVerdict_written verdict i small
    exact ⟨event, List.mem_append_right _ member, write⟩

/-- Reuse the checked verifier paths and expose the actual verdict store when
the API returns status zero. The invalid-key path does not publish a verdict. -/
theorem verifierPublication {s : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (curve : CurveConstants s) (ops : VerifySignatureOperands s paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ instructionBound ∧
      Returned s out (reference (entryInput s)) ∧
      ReplayReady paint known (events.map observationAccesses) ∧
      (out.readReg64 .x0 = 0 → ∀ i < 8, ∃ event ∈ events,
        s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes) ∧
      (reference (entryInput s) = .invalidKey → ∀ event ∈ events, ∀ a,
        (observedAccessEvent event).writes a → (stack s).Contains a) := by
  cases key : liftX (inputTag s) (inputX s) with
  | none =>
      obtain ⟨events, out, path, shape, bound, pc, live, sp, status, saved, frame⟩ := entry.reject key
      have answer : reference (entryInput s) = .invalidKey := by
        simp only [reference, entryInput, key]
      rw [answer]
      refine ⟨events, out, path, bound.trans (by decide +kernel),
        ⟨pc, live, sp, status, saved, ?_, fun a hs _ => frame a hs⟩, verifyRejectReady entry shape paint known ops.key ops.image, ?_,
        fun _ => entry.rejectWritesStack shape⟩
      · apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
        intro i
        apply frame
        intro onStack
        have inOutput := caller_region_contains_offset (output s) entry.outputGrant.toReadable.valid i.val
          (by change i.val < 8; exact i.isLt)
        exact entry.stackOutput _ ⟨onStack, inOutput⟩
      · intro zero
        exact (by decide : (0 : BitVec 64) ≠ 5#64) (zero.symm.trans status) |>.elim
  | some point =>
      cases valid : signatureAllowed (inputR s) (inputS s) with
      | false =>
          have answer : reference (entryInput s) = .checked false := by
            simp only [reference, entryInput, key, valid, Bool.false_eq_true, if_false]
          obtain ⟨events, out, path, bound, returned, ready, published⟩ := rejectedVerdict entry ops key valid
          exact ⟨events, out, path, bound.trans (by decide +kernel), answer ▸ returned, ready, fun _ => published, fun h => by rw [answer] at h; contradiction⟩
      | true =>
          have answer : reference (entryInput s) = .checked (expectedCheck s point) := by
            simp only [reference, entryInput, key, valid, if_true, expectedCheck, expectedPoint]
          obtain ⟨events, out, path, bound, returned, ready, written⟩ := admittedVerdict entry curve ops digest key valid
          exact ⟨events, out, path, bound, answer ▸ returned, ready, fun _ => written, fun h => by rw [answer] at h; contradiction⟩


/-- For a checked replay on original memory, every byte of a published verdict
is initialized by the observed store, so the following ENR load needs only its
raw read permission. -/
theorem replayedVerdict_read {before final : State} {imageAt : Routine → Program}
    {events : List InstructionObservation} (path : LinkedExecution imageAt before events final)
    (paint : BitVec 64 → Bool) (s : State) (known : BitVec 64 → Prop)
    (initial : before = s.setMem (eagerOn paint s.mem))
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (ready : ReplayReady paint known (events.map observationAccesses))
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true)
    (published : final.readReg64 .x0 = 0 → ∀ i < 8, ∃ event ∈ events,
      before.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes) :
    ∃ out, LinkedExecution imageAt s events out ∧ final = out.setMem (eagerOn paint out.mem) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  obtain ⟨out, path, finalEq, eager⟩ := replayCryptoPath path paint s known initial clean ready
  refine ⟨out, path, finalEq, fun ok => ?_⟩
  have ghostOK : final.readReg64 .x0 = 0 := by rw [finalEq]; exact ok
  have writes : ∀ i < 8, replayWritten known (events.map observationAccesses)
      (s.readReg64 .x3 + BitVec.ofNat 64 i) := by
    intro i fits
    obtain ⟨event, present, wrote⟩ := published ghostOK i fits
    apply replayWritten_iff.mpr
    refine .inr ⟨observationAccesses event, List.mem_map_of_mem present, ?_⟩
    rw [initial] at wrote
    exact wrote
  have perms : out.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true := by
    have same (address : BitVec 64) (count : Nat) :
        out.mem.allPerm (fun p => p.r) address count =
          s.mem.allPerm (fun p => p.r) address count := by
      induction count generalizing address with
      | zero => rfl
      | succ n ih =>
          simp only [Memory.allPerm, path.keeps_permissions, ih]
    rw [same]
    exact rawRead
  simp only [Memory.canRead, Bool.and_eq_true]
  exact ⟨perms, (allEager_iff _ _ _).mpr fun i fits => eager _ (writes i fits)⟩


private theorem input_eagerOn (s : State) (paint : BitVec 64 → Bool) :
    entryInput (s.setMem (eagerOn paint s.mem)) = entryInput s := by
  have regs (r : Reg) : (s.setMem (eagerOn paint s.mem)).readReg64 r = s.readReg64 r := by cases r <;> rfl
  have mem : (s.setMem (eagerOn paint s.mem)).mem = eagerOn paint s.mem := rfl
  simp only [entryInput, inputTag, inputX, inputHash, inputR, inputS, AES128GHASH.RV64.octets,
    regs, mem, eagerOn_read8]

private theorem read64_eagerOn (mem : Memory) (paint : BitVec 64 → Bool) (a : BitVec 64) :
    (eagerOn paint mem).read64 a = mem.read64 a := by
  simp [Memory.read64]

private theorem replayedWord {s out : State} {paint : BitVec 64 → Bool} {answer : Result}
    (returned : Returned (s.setMem (eagerOn paint s.mem)) (out.setMem (eagerOn paint out.mem)) answer) :
    out.mem.read64 (s.readReg64 .x3) =
      match answer with
      | .invalidKey => s.mem.read64 (s.readReg64 .x3)
      | .checked value => if value then 1 else 0 := by
  have inputMem : (s.setMem (eagerOn paint s.mem)).mem = eagerOn paint s.mem := rfl
  have outMem : (out.setMem (eagerOn paint out.mem)).mem = eagerOn paint out.mem := rfl
  have ptr : (s.setMem (eagerOn paint s.mem)).readReg64 .x3 = s.readReg64 .x3 := rfl
  cases answer <;> simpa only [inputMem, outMem, ptr, read64_eagerOn] using returned.resultWord

private theorem replayedReturned {s out : State} {paint : BitVec 64 → Bool} {answer : Result}
    (returned : Returned (s.setMem (eagerOn paint s.mem)) (out.setMem (eagerOn paint out.mem)) answer)
    (frame : ∀ a, ¬ (stack s).Contains a →
      (answer = .invalidKey ∨ ¬ (output s).Contains a) → out.mem.cells a = s.mem.cells a) :
    Returned s out answer := by
  cases answer <;>
    exact ⟨returned.continuation, returned.live, returned.stackRestored,
      returned.status, returned.abiSaved, replayedWord returned, frame⟩

/-- Instantiate the checked verification package on a proof-only memory view,
then recover the result, frame, exact trace and verdict readability on the
original memory from the temporal access proof. -/
theorem replayVerifier {s : State} (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (unpainted : ∀ a, ¬ (stack s).Contains a → ¬ (output s).Contains a → paint a = false)
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true)
    (entry : Entry (s.setMem (eagerOn paint s.mem))) (curve : CurveConstants (s.setMem (eagerOn paint s.mem)))
    (ops : VerifySignatureOperands (s.setMem (eagerOn paint s.mem)) paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ instructionBound ∧
      Returned s out (reference (entryInput s)) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  let ghost := s.setMem (eagerOn paint s.mem)
  obtain ⟨events, shadow, path, bound, returned, ready, published, absent⟩ := verifierPublication entry curve ops digest
  change Returned ghost shadow (reference (entryInput ghost)) at returned
  rw [input_eagerOn] at returned
  obtain ⟨out, run, same, readable⟩ :=
    replayedVerdict_read path paint s known rfl clean ready rawRead published
  subst shadow
  refine ⟨events, out, run, bound, replayedReturned returned ?_, readable⟩
  intro a hs ho
  rcases ho with absentKey | outOfVerdict
  · have key : reference (entryInput ghost) = .invalidKey := by rwa [input_eagerOn]
    exact cryptoUnwritten run a (fun ev seen wrote => hs (absent key ev seen a wrote))
  · have noPaint := unpainted a hs outOfVerdict
    have kept := returned.frame a hs (.inr outOfVerdict)
    change (eagerOn paint out.mem).cells a = (eagerOn paint s.mem).cells a at kept
    simpa only [eagerOn_cells (.inl noPaint)] using kept


end Discv5.ENRDecode.ARM64
