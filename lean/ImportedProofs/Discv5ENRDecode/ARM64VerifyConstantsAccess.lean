import ImportedProofs.Discv5ENRDecode.ARM64VerifySetupStores
import ImportedProofs.Discv5ENRDecode.ARM64PowCopyAccess
import ImportedProofs.Secp256k1Verify.ARM64.PrepareConstants

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1Verify.ARM64
open Discv5.Imported.Secp256k1LiftX (ProjectivePoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem verifyCopyLimbsReady (s : State) (dst src : Reg) (outOff inOff : BitVec 12)
    (different : dst ≠ .x13) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : availableSpan paint known (s.readReg64 src + inOff.zeroExtend 64) 32) :
    ReplayReady paint known ((decodedEvents (copyLimbs dst src outOff.toNat inOff.toNat) s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents (copyLimbs dst src outOff.toNat inOff.toNat) s).map observationAccesses)
      (s.readReg64 dst + outOff.zeroExtend 64 + BitVec.ofNat 64 i) := by
  have same : copyLimbs dst src outOff.toNat inOff.toNat =
      Crypto.P256.ModPow.ARM64.copyWords dst src outOff inOff := by
    have offset (v : BitVec 12) : (↑v.toNat : BitVec 12) = v := BitVec.ofNat_toNat 12 v
    simp only [copyLimbs, Crypto.P256.ModPow.ARM64.copyWords, offset]
  rw [same]
  exact powCopyReady s dst src outOff inOff different paint known source

private theorem verifyCopyOrderReady {s t : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (table : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset)
    (image : availableSpan paint known s.pc 0x1418) :
    ReplayReady paint known ((decodedEvents copyOrderR2 t).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents copyOrderR2 t).map observationAccesses)
      (t.sp + 800#64 + BitVec.ofNat 64 i) := by
  let start := [address .x16 .sp 0]
  let mid := runDecoded start t
  let opening := decodedEvents start t
  have ptr : mid.readReg64 .x26 = t.readReg64 .x26 := rfl
  have dst : mid.readReg64 .x16 = t.sp := by
    simp [mid, start, address, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, addWithCarry64_add, Reg.x16]
  have source : availableSpan paint (replayWritten known (opening.map observationAccesses))
      (mid.readReg64 .x26 + 72#64) 32 := by
    rw [ptr, table, BitVec.add_assoc]
    exact availableSpan_after (availableSpan_slice image (orderRecordOffset + 72) 32 (by decide +kernel)) _
  obtain ⟨ready, wrote⟩ := verifyCopyLimbsReady mid .x16 .x26 800 72 (by decide) paint _ source
  change ReplayReady paint known ((decodedEvents (start ++ copyLimbs .x16 .x26 800 72) t).map observationAccesses) ∧ _
  rw [decodedEvents_append, List.map_append, replayReady_append]
  constructor
  · exact ⟨keccakReadyNoReads (wrapperNoRead_events (by decide) _), ready⟩
  · intro i small
    change replayWritten known ((decodedEvents (start ++ copyLimbs .x16 .x26 800 72) t).map observationAccesses) _
    rw [decodedEvents_append, List.map_append, replayWritten_append, ← dst]
    exact wrote i small

private theorem verifyGeneratorFragment {s t : State} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {outOff inOff : BitVec 12} {sourceOffset : Nat}
    (ptr : t.readReg64 .x17 + inOff.zeroExtend 64 = s.pc + BitVec.ofNat 64 sourceOffset)
    (fits : sourceOffset + 32 ≤ 0x1418) (image : availableSpan paint known s.pc 0x1418) :
    ReplayReady paint known ((decodedEvents (copyLimbs .sp .x17 outOff.toNat inOff.toNat) t).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents (copyLimbs .sp .x17 outOff.toNat inOff.toNat) t).map observationAccesses)
      (t.sp + outOff.zeroExtend 64 + BitVec.ofNat 64 i) := by
  apply verifyCopyLimbsReady _ _ _ _ _ (by decide) _ _
  rw [ptr]
  exact availableSpan_slice image sourceOffset 32 fits

private theorem verifyGeneratorReady {s t : State} {front : List InstructionObservation}
    (entry : Entry s) (run : LinkedExecution (images s.pc) s front t)
    (pc : t.pc = s.pc + 0x168#64) (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (frame : BodyFrame s t) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (image : availableSpan paint known s.pc 0x1418) :
    let trace := decodedEvents copyGenerator t
    ReplayReady paint known (trace.map observationAccesses) ∧
    (∀ off ∈ [96#64, 128#64, 160#64], ∀ i < 32,
      replayWritten known (trace.map observationAccesses) (t.sp + off + BitVec.ofNat 64 i)) := by
  let a := (t.writeReg64 .x17 (t.pc + 0x11b0#64)).advancePC
  have runA := entry.tablePointer run 0x168 0x11b0#64 generator_pointer_checked pc live
  have pcA : a.pc = s.pc + BitVec.ofNat 64 0x16c := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ptrA : a.readReg64 .x17 = s.pc + 0x1318#64 := by
    change t.pc + 0x11b0#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ptrX : a.readReg64 .x17 + BitVec.ofNat 64 0 = s.pc + BitVec.ofNat 64 0x1318 := by
    rw [ptrA, BitVec.add_zero]
  have startFrame : BodyFrame s a := frame.transfer (fun _ _ => rfl)
  obtain ⟨tailX, x, runX, _, pcX, retX, ptrAfterX, _, eventsX, endX⟩ :=
    entry.copyTable runA 0x16c 96 0x1318 0 generator_x_checked pcA sp live startFrame ptrX
      (by decide) (by decide) (by decide)
  have ptrY : x.readReg64 .x17 + BitVec.ofNat 64 32 = s.pc + BitVec.ofNat 64 0x1338 := by
    rw [ptrAfterX, ptrA, BitVec.add_assoc]
    rfl
  have spX : x.sp = s.sp - 928#64 := retX.stack.trans sp
  obtain ⟨tailY, y, _, _, pcY, retY, _, _, eventsY, endY⟩ :=
    entry.copyTable runX 0x184 128 0x1338 32 generator_y_checked pcX spX retX.live retX.frame ptrY
      (by decide) (by decide) (by decide)
  let b := (y.writeReg64 .x17 (y.pc + 0x10ac#64)).advancePC
  have ptrZ : b.readReg64 .x17 + BitVec.ofNat 64 40 = s.pc + BitVec.ofNat 64 0x1270 := by
    change (y.pc + 0x10ac#64) + 40#64 = _
    rw [pcY, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  let openingX := decodedEvents [.adr false .x17 0x11b0] t
  let openingZ := decodedEvents [.adr false .x17 0x10ac] y
  let tailZ := decodedEvents (copyLimbs .sp .x17 160 40) b
  let phases := openingX ++ (tailX ++ (tailY ++ (openingZ ++ tailZ)))
  have adrA : a = runDecoded [.adr false .x17 0x11b0] t := rfl
  have adrB : b = runDecoded [.adr false .x17 0x10ac] y := rfl
  change tailX = decodedEvents (copyLimbs .sp .x17 96 0) a at eventsX
  change x = runDecoded (copyLimbs .sp .x17 96 0) a at endX
  have exactTrace : decodedEvents copyGenerator t = phases := by
    simp only [phases, openingX, openingZ, tailZ, copyGenerator, decodedEvents_append, ← adrA,
      ← endX, ← endY, ← adrB, eventsX, eventsY, List.append_assoc]
  change ReplayReady paint known ((decodedEvents copyGenerator t).map observationAccesses) ∧ _
  rw [exactTrace]
  have xSP : x.sp = t.sp := retX.stack
  have ySP : y.sp = x.sp := retY.stack
  constructor
  · change ReplayReady paint known ((openingX ++ (tailX ++ (tailY ++ (openingZ ++ tailZ)))).map observationAccesses)
    simp only [List.map_append, replayReady_append]
    refine ⟨keccakReadyNoReads (wrapperNoRead_events (by decide) _), ?_, ?_, ?_, ?_⟩
    · rw [eventsX]
      exact (verifyGeneratorFragment (outOff := 96#12) (inOff := 0#12) ptrX (by decide)
        (availableSpan_after image _)).1
    · rw [eventsY]
      exact (verifyGeneratorFragment (outOff := 128#12) (inOff := 32#12) ptrY (by decide)
        (availableSpan_after (availableSpan_after image _) _)).1
    · exact keccakReadyNoReads (wrapperNoRead_events (by decide) _)
    · exact (verifyGeneratorFragment (outOff := 160#12) (inOff := 40#12) ptrZ (by decide)
        (availableSpan_after (availableSpan_after (availableSpan_after (availableSpan_after image _) _) _) _)).1
  · intro off member i small
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · have wrote := (verifyGeneratorFragment (outOff := 96#12) (inOff := 0#12) ptrX (by decide) image).2 i small
      have publication : replayWritten known (tailX.map observationAccesses) (t.sp + 96#64 + BitVec.ofNat 64 i) := by
        rw [eventsX]
        exact wrote
      exact knownFromEarlier (fun event hm => List.mem_append_right _ (List.mem_append_left _ hm)) publication
    · have wrote := (verifyGeneratorFragment (outOff := 128#12) (inOff := 32#12) ptrY (by decide) image).2 i small
      have publication : replayWritten known (tailY.map observationAccesses) (t.sp + 128#64 + BitVec.ofNat 64 i) := by
        rw [eventsY, ← xSP]
        exact wrote
      exact knownFromEarlier (fun event hm => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hm))) publication
    · have wrote := (verifyGeneratorFragment (outOff := 160#12) (inOff := 40#12) ptrZ (by decide) image).2 i small
      have publication : replayWritten known (tailZ.map observationAccesses) (t.sp + 160#64 + BitVec.ofNat 64 i) := by
        rw [← xSP, ← ySP]
        exact wrote
      exact knownFromEarlier (fun event hm => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ hm)))) publication

theorem verifyConstantSetupReady {s t : State} {point : ProjectivePoint} {front : List InstructionObservation}
    (entry : Entry s) (run : LinkedExecution (images s.pc) s front t) (saved : HashSaved s t point)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (image : availableSpan paint known s.pc 0x1418) :
    let trace := decodedEvents (storeOne ++ copyOrderR2 ++ copyGenerator) t
    ReplayReady paint known (trace.map observationAccesses) ∧
    (∀ off ∈ [768#64, 800#64, 96#64, 128#64, 160#64], ∀ i < 32,
      replayWritten known (trace.map observationAccesses) (t.sp + off + BitVec.ofNat 64 i)) := by
  obtain ⟨traceOne, one, runOne, _, pcOne, oneRet, _, traceOneEq, endOne⟩ :=
    entry.oneSetup run saved.pc saved.stack saved.live saved.frame
  obtain ⟨traceR2, r2, runR2, _, pcR2, r2Ret, _, traceR2Eq, endR2⟩ :=
    entry.r2Setup runOne pcOne (oneRet.stack.trans saved.stack) oneRet.live
      (oneRet.modulus.trans saved.orderRecord) oneRet.frame
  let traceGen := decodedEvents copyGenerator r2
  let phases := traceOne ++ (traceR2 ++ traceGen)
  have traceEq : decodedEvents (storeOne ++ copyOrderR2 ++ copyGenerator) t = phases := by
    simp only [phases, traceGen, decodedEvents_append, List.append_assoc]
    rw [traceOneEq, traceR2Eq, endR2, endOne]
  change ReplayReady paint known ((decodedEvents (storeOne ++ copyOrderR2 ++ copyGenerator) t).map observationAccesses) ∧ _
  rw [traceEq]
  constructor
  · change ReplayReady paint known ((traceOne ++ (traceR2 ++ traceGen)).map observationAccesses)
    simp only [List.map_append, replayReady_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [traceOneEq]
      exact keccakReadyNoReads (wrapperNoRead_events (by decide) _)
    · rw [traceR2Eq]
      exact (verifyCopyOrderReady (oneRet.modulus.trans saved.orderRecord) (availableSpan_after image _)).1
    · exact (verifyGeneratorReady entry runR2 pcR2 (r2Ret.stack.trans (oneRet.stack.trans saved.stack))
        r2Ret.live r2Ret.frame paint _ (availableSpan_after (availableSpan_after image _) _)).1
  · intro off member i small
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | other
    · have wrote : replayWritten known (traceOne.map observationAccesses) (t.sp + 768#64 + BitVec.ofNat 64 i) := by
        rw [traceOneEq]
        exact verifyStoreOneWritten t known i small
      exact knownFromEarlier (fun event hm => List.mem_append_left _ hm) wrote
    · have wrote : replayWritten known (traceR2.map observationAccesses) (t.sp + 800#64 + BitVec.ofNat 64 i) := by
        rw [traceR2Eq, ← oneRet.stack]
        exact (verifyCopyOrderReady (oneRet.modulus.trans saved.orderRecord) image).2 i small
      exact knownFromEarlier (fun event hm => List.mem_append_right _ (List.mem_append_left _ hm)) wrote
    · have wrote : replayWritten known (traceGen.map observationAccesses) (t.sp + off + BitVec.ofNat 64 i) := by
        rw [← oneRet.stack, ← r2Ret.stack]
        exact (verifyGeneratorReady entry runR2 pcR2 (r2Ret.stack.trans (oneRet.stack.trans saved.stack))
          r2Ret.live r2Ret.frame paint known image).2 off (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using other) i small
      exact knownFromEarlier (fun event hm => List.mem_append_right _ (List.mem_append_right _ hm)) wrote

end Discv5.ENRDecode.ARM64
