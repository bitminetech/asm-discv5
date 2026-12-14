import ImportedProofs.Discv5ENRDecode.ARM64PointAddBodyAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointCopiesAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointFrameAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enter_code frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.Imported.Secp256k1PointAdd.ARM64

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem pointAddEntryReady {base : BitVec 64} (inv : Invocation base) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (first : availableSpan paint known (source inv.cpu .first).base 96)
    (second : availableSpan paint known (source inv.cpu .second).base 96)
    :
    let events := decodedEvents entry inv.cpu
    ReplayReady paint known (events.map observationAccesses) ∧
    (∀ ev ∈ frameEnterEvents inv.cpu.pc inv.cpu.sp 96#64, ev ∈ events) ∧
    ∀ off ∈ [0, 32, 64, 96, 128, 160], availableSpan paint (replayWritten known (events.map observationAccesses))
      ((stack inv.cpu).base + BitVec.ofNat 64 off) 32 := by
  let openCode := saveCode 96#64 ++ setup
  let opened := openedState inv.cpu
  let openTrace := decodedEvents openCode inv.cpu
  have frameAligned := stack_alignment _ inv.aligned
  have writes (i : Fin 12) : inv.cpu.mem.canWrite (inv.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← spill_base]
    exact caller_region_write _ _ (spill_valid inv.stackValid)
      (fun p hp => inv.stackWrite p (spill_inside inv.stackValid p hp)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have model : runDecoded openCode inv.cpu = opened := by
    rw [run_append]
    exact congrArg (runDecoded setup) (enter_code _ _ inv.aligned frameAligned writes)
  obtain ⟨start, saved⟩ := pointFrameEntryReady inv.aligned frameAligned writes (by decide +kernel) paint known
    (setup := setup)
  obtain ⟨_, openedProperties⟩ := open_invocation inv
  have stable1 : StablePointCopyRegister .x1 := .inr ⟨1#5, rfl, by decide⟩
  have source1 : availableSpan paint (replayWritten known (openTrace.map observationAccesses))
      (opened.readReg64 .x1 + BitVec.ofNat 64 0) 96 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show opened.readReg64 .x1 = (source inv.cpu .first).base from openedProperties.sourceAt .first]
    exact availableSpan_after first _
  obtain ⟨firstReady, firstWrote⟩ := pointCopy96Ready opened .sp .x1 0 0 (.inl rfl) stable1 (by decide)
    (by decide) paint _ source1
  let firstCopy := pointCopy96 .sp .x1 0 0
  let mid := runDecoded firstCopy opened
  let copiedFirst := decodedEvents firstCopy opened
  let copiedSecond := decodedEvents (pointCopy96 .sp .x2 96 0) mid
  let afterOpen := replayWritten known (openTrace.map observationAccesses)
  let afterFirst := replayWritten afterOpen (copiedFirst.map observationAccesses)
  have stable2 : StablePointCopyRegister .x2 := .inr ⟨2#5, rfl, by decide⟩
  have secondPtr : mid.readReg64 .x2 = (source inv.cpu .second).base :=
    (pointCopy96Keeps stable2 _ _ _ _ _).trans (openedProperties.sourceAt .second)
  have source2 : availableSpan paint afterFirst (mid.readReg64 .x2 + BitVec.ofNat 64 0) 96 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, secondPtr]
    exact availableSpan_after (availableSpan_after second _) _
  obtain ⟨secondReady, secondWrote⟩ := pointCopy96Ready mid .sp .x2 96 0 (.inl rfl) stable2 (by decide)
    (by decide) paint afterFirst source2
  have traceEq : decodedEvents entry inv.cpu = openTrace ++ copiedFirst ++ copiedSecond := by
    change decodedEvents (openCode ++ firstCopy ++ pointCopy96 .sp .x2 96 0) inv.cpu = _
    rw [decodedEvents_append (openCode ++ firstCopy), decodedEvents_append openCode firstCopy,
      run_append openCode firstCopy, model]
  change ReplayReady paint known ((decodedEvents entry inv.cpu).map observationAccesses) ∧ _
  rw [traceEq]
  refine ⟨by simp only [List.map_append, replayReady_append]; exact ⟨⟨start, firstReady⟩, secondReady⟩,
    fun e member => List.mem_append_left _ (List.mem_append_left _ (saved e member)), ?_⟩
  intro off member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have firstSpan : availableSpan paint (replayWritten known ((openTrace ++ copiedFirst ++ copiedSecond).map observationAccesses))
      (stack inv.cpu).base 96 := by
    intro i small _
    rw [List.map_append, List.map_append, replayWritten_append, replayWritten_append, ← openedProperties.body.stackAt]
    exact replayWritten_iff.mpr (.inl (by
      simpa only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] using firstWrote i small))
  have secondSpan : availableSpan paint (replayWritten known ((openTrace ++ copiedFirst ++ copiedSecond).map observationAccesses))
      ((stack inv.cpu).base + 96#64) 96 := by
    intro i small _
    have same : mid.sp = opened.sp := pointCopy96Keeps (.inl rfl : StablePointCopyRegister .sp) _ _ _ _ _
    rw [List.map_append, List.map_append, replayWritten_append, replayWritten_append, ← openedProperties.body.stackAt, ← same]
    exact secondWrote i small
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact availableSpan_slice firstSpan 0 32 (by decide)
  · exact availableSpan_slice firstSpan 32 32 (by decide)
  · exact availableSpan_slice firstSpan 64 32 (by decide)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (availableSpan_slice secondSpan 0 32 (by decide))
  · simpa only [BitVec.add_assoc] using (availableSpan_slice secondSpan 32 32 (by decide))
  · simpa only [BitVec.add_assoc] using (availableSpan_slice secondSpan 64 32 (by decide))

end Discv5.ENRDecode.ARM64
