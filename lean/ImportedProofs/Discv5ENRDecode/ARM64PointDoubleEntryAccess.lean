import ImportedProofs.Discv5ENRDecode.ARM64PointDoubleBodyAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointCopiesAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointFrameAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enter_code frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.Imported.Secp256k1PointDouble.ARM64

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem pointDoubleEntryReady {base : BitVec 64} (inv : Invocation base) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (first : availableSpan paint known (source inv.cpu).base 96)
    :
    let events := decodedEvents entry inv.cpu
    ReplayReady paint known (events.map observationAccesses) ∧
    (∀ ev ∈ frameEnterEvents inv.cpu.pc inv.cpu.sp 96#64, ev ∈ events) ∧
    ∀ off ∈ [0, 32, 64], availableSpan paint (replayWritten known (events.map observationAccesses))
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
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, openedProperties.sourceAt]
    exact availableSpan_after first _
  obtain ⟨firstReady, firstWrote⟩ := pointCopy96Ready opened .sp .x1 0 0 (.inl rfl) stable1 (by decide)
    (by decide) paint _ source1
  let copied := decodedEvents (pointCopy96 .sp .x1 0 0) opened
  have traceEq : decodedEvents entry inv.cpu = openTrace ++ copied := by
    change decodedEvents (openCode ++ pointCopy96 .sp .x1 0 0) inv.cpu = _
    rw [decodedEvents_append, model]
  change ReplayReady paint known ((decodedEvents entry inv.cpu).map observationAccesses) ∧ _
  rw [traceEq]
  refine ⟨by rw [List.map_append, replayReady_append]; exact ⟨start, firstReady⟩,
    fun e member => List.mem_append_left _ (saved e member), ?_⟩
  have init : availableSpan paint (replayWritten known ((openTrace ++ copied).map observationAccesses))
      (stack inv.cpu).base 96 := by
    intro i inside _
    rw [List.map_append, replayWritten_append, ← openedProperties.body.stackAt]
    simpa only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] using firstWrote i inside
  intro off indexed
  exact availableSpan_slice init off 32 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at indexed
    rcases indexed with rfl | rfl | rfl <;> decide)

end Discv5.ENRDecode.ARM64
