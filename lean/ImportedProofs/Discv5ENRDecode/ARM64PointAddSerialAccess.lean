import ImportedProofs.Discv5ENRDecode.ARM64PointAddEntryAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1PointAdd.ARM64

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

theorem pointAddSerialReady {base : BitVec 64} {inv : Invocation base}
    {events : List InstructionObservation} {out : State} (effect : SerialEffect inv events out)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (first : availableSpan paint known (source inv.cpu .first).base 96)
    (second : availableSpan paint known (source inv.cpu .second).base 96)
    (table : availableSpan paint known (modulus base).base 40) (constant : availableSpan paint known (b3 base).base 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 96, replayWritten known (events.map observationAccesses)
      ((destination inv.cpu).base + BitVec.ofNat 64 i) := by
  obtain ⟨result, bodyTrace, _, walk, body, published, _, rfl⟩ := effect.phases.decompose
  let firstTrace := decodedEvents entry inv.cpu
  let publishTrace := decodedEvents publications result
  let publishing := runDecoded publications result
  let beforeReturn := (firstTrace ++ bodyTrace) ++ publishTrace
  let afterEntry := replayWritten known (firstTrace.map observationAccesses)
  let afterBody := replayWritten afterEntry (bodyTrace.map observationAccesses)
  obtain ⟨entryReady, spilled, initialized⟩ := pointAddEntryReady inv paint known first second
  obtain ⟨bodyReady, calculated⟩ := pointAddBodyReady walk paint afterEntry initialized
    (availableSpan_after table _) (availableSpan_after constant _)
  have pointReady : availableSpan paint afterBody (result.sp + BitVec.ofNat 64 352) 96 := by
    rw [body.stackAt]
    have a := calculated 352 (by decide)
    have b := calculated 384 (by decide)
    have c := calculated 416 (by decide)
    have low := availableSpan_join a (by simpa only [BitVec.add_assoc] using b)
    exact availableSpan_join low (by simpa only [BitVec.add_assoc] using c)
  have dst : StablePointCopyRegister .x19 := .inr ⟨19#5, rfl, by decide⟩
  obtain ⟨publishingReady, wrote⟩ :=
    pointCopy96Ready result .x19 .sp 0 352 dst (.inl rfl) (by decide) (by decide) paint afterBody pointReady
  let pop := address .sp .sp 448
  have popSP : (runDecoded [pop] publishing).sp = inv.cpu.sp - 96#64 := by
    rw [show pop = address .sp .sp 448 from rfl, pop_effect]
    change publishing.sp + 448#64 = _
    rw [show publishing.sp = _ from published.sp]
    change inv.cpu.sp - 544#64 + 448#64 = _
    bv_omega
  have align : (runDecoded [pop] publishing).spAligned = true := by
    change ((runDecoded [pop] publishing).sp &&& 15#64 == 0#64) = true
    rw [popSP, stack_alignment _ inv.aligned]
    rfl
  have readGrant (i : Fin 12) : (runDecoded [pop] publishing).mem.canRead
      ((runDecoded [pop] publishing).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [popSP, ← spill_base]
    change publishing.mem.canRead _ _ = true
    exact caller_region_read _ _ (spill_valid inv.stackValid)
      (fun p hp => published.readable _ _ (inv.stackRead p (spill_inside inv.stackValid p hp))) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have restored := pointFrameLeaveReady (initial := inv.cpu) (before := beforeReturn) (by decide : wrapperNoRead pop = true)
    popSP align readGrant (fun ev prior => List.mem_append_left _ (List.mem_append_left _ (spilled ev prior))) paint known
  change ReplayReady paint known ((beforeReturn ++ decodedEvents unwind publishing).map observationAccesses) ∧ _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, restored⟩
    change ReplayReady paint known (((firstTrace ++ bodyTrace) ++ publishTrace).map observationAccesses)
    simp only [List.map_append, replayReady_append]
    exact ⟨⟨entryReady, bodyReady⟩, publishingReady⟩
  · intro i small
    have publishedByte : replayWritten afterBody (publishTrace.map observationAccesses)
        ((destination inv.cpu).base + BitVec.ofNat 64 i) := by
      rw [← body.destinationAt]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using wrote i small
    change replayWritten known ((beforeReturn ++ decodedEvents unwind publishing).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    apply replayWritten_iff.mpr
    left
    change replayWritten known (((firstTrace ++ bodyTrace) ++ publishTrace).map observationAccesses) _
    simp only [List.map_append, replayWritten_append]
    exact publishedByte

end Discv5.ENRDecode.ARM64
