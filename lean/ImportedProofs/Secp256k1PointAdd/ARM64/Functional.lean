import ImportedProofs.Secp256k1PointAdd.Projective
import ImportedProofs.Secp256k1PointAdd.ARM64.Return

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def inputPoint {base : Word} (inv : Invocation base) (input : Input) : Point FieldElement :=
  pointAt inv.cpu.mem (source inv.cpu input).base

def outputPoint {base : Word} (inv : Invocation base) (out : Arm64.State) : Point FieldElement :=
  pointAt out.mem (destination inv.cpu).base

structure Output {base : Word} (inv : Invocation base) (out : Arm64.State) : Prop where
  value : outputPoint inv out = calculate (inputPoint inv .first) (inputPoint inv .second)
  reducedX : ValueAt out.mem (destination inv.cpu).base < prime
  reducedY : ValueAt out.mem ((destination inv.cpu).base + 32#64) < prime
  reducedZ : ValueAt out.mem ((destination inv.cpu).base + 64#64) < prime

theorem Output.adds {base : Word} {inv : Invocation base} {out : Arm64.State} (h : Output inv out) :
    Adds (inputPoint inv .first) (inputPoint inv .second) (outputPoint inv out) := by
  rw [h.value]
  exact calculate_adds _ _ (inv.point .first) (inv.point .second)

def instructionCount : Nat := 3722

structure TraceStages {base : Word} (inv : Invocation base)
    (trace : List InstructionObservation) (out : Arm64.State) : Prop where
  decompose : ∃ computedPoint calcTrace,
    CaptureState inv (runDecoded entry inv.cpu) (base + 188#64) ∧
    BodyWalk inv sites (runDecoded entry inv.cpu) calcTrace computedPoint ∧
    BodyState inv computedPoint (base + 848#64) ∧
    PublishState inv computedPoint (runDecoded publications computedPoint) (base + 920#64) ∧
    out = runDecoded unwind (runDecoded publications computedPoint) ∧
    trace = ((Crypto.HMACSHA256.ARM64.decodedEvents entry inv.cpu ++ calcTrace) ++
      Crypto.HMACSHA256.ARM64.decodedEvents publications computedPoint) ++
      Crypto.HMACSHA256.ARM64.decodedEvents unwind (runDecoded publications computedPoint)

structure SerialEffect {base : Word} (inv : Invocation base)
    (trace : List InstructionObservation) (out : Arm64.State) : Prop where
  run : LinkedExecution (images base) inv.cpu trace out
  steps : trace.length = instructionCount
  returned : Returned inv.cpu out
  output : Output inv out
  frame : ∀ p, ¬ (stack inv.cpu).Contains p → ¬ (destination inv.cpu).Contains p →
    out.mem.cells p = inv.cpu.mem.cells p
  phases : TraceStages inv trace out

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem execute_serial {base : Word} (inv : Invocation base) :
    ∃ trace out, SerialEffect inv trace out := by
  let before := Crypto.HMACSHA256.ARM64.decodedEvents entry inv.cpu
  obtain ⟨entryRun, entryCount, captured, input⟩ := enter inv
  obtain ⟨map, computed, x, y, z⟩ := plan_values (inputPoint inv .first) (inputPoint inv .second)
  rw [← exact_order] at computed
  obtain ⟨computedPoint, calcTrace, bodyRun, bodyCount, body, values, localsFrame, walk⟩ :=
    run_body inv sites (fun _ h => h) complete_body captured.body input computed
  have saved : SpillIntact inv.cpu computedPoint.mem := by
    intro p hp
    have apart := regionSlices_disjoint (stack inv.cpu) 0 448 448 96
      inv.stackValid (by decide) (by change 448 + 96 ≤ 544; decide)
    exact (localsFrame p (fun h => apart p ⟨h, hp⟩)).trans (captured.spilled p hp)
  let publishing := runDecoded publications computedPoint
  let storeTrace := Crypto.HMACSHA256.ARM64.decodedEvents publications computedPoint
  obtain ⟨storeRun, storeCount, published, vx, vy, vz⟩ := publish inv body saved
  obtain ⟨tail, returned, sameMemory⟩ := unwind_at inv published
  have run := ((entryRun.append bodyRun).append storeRun).append tail
  have count : (((before ++ calcTrace) ++ storeTrace) ++ Crypto.HMACSHA256.ARM64.decodedEvents unwind publishing).length = instructionCount := by
    rw [List.length_append, List.length_append, List.length_append, entryCount, bodyCount, body_count,
      storeCount, decodedEvents_length]
    rfl
  have xOut := values .x3 _ x
  have yOut := values .y3 _ y
  have zOut := values .z3 _ z
  let out := runDecoded unwind publishing
  have decodedX : ValueAt out.mem (destination inv.cpu).base = slotValue inv.cpu computedPoint.mem .x3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vx]
  have decodedY : ValueAt out.mem ((destination inv.cpu).base + 32#64) = slotValue inv.cpu computedPoint.mem .y3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vy]
  have decodedZ : ValueAt out.mem ((destination inv.cpu).base + 64#64) = slotValue inv.cpu computedPoint.mem .z3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vz]
  refine ⟨_, out, ⟨run, count, returned, ⟨?_, decodedX.symm ▸ xOut.1, decodedY.symm ▸ yOut.1, decodedZ.symm ▸ zOut.1⟩, ?_, ⟨computedPoint, calcTrace, captured, walk, body, published, rfl, rfl⟩⟩⟩
  · unfold outputPoint pointAt montgomeryPoint
    rw [decodedX, decodedY, decodedZ, xOut.2, yOut.2, zOut.2]
  · intro p hs ho
    rw [sameMemory]
    exact (published.frame p ho).trans (body.readonly p hs)

end Discv5.Imported.Secp256k1PointAdd.ARM64
