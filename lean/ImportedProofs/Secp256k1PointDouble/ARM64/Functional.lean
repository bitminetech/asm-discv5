import ImportedProofs.Secp256k1PointDouble.ARM64.Return

namespace Discv5.Imported.Secp256k1PointDouble.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def inputPoint {base : Word} (inv : Invocation base) : Point FieldElement :=
  pointAt inv.cpu.mem (source inv.cpu).base

def outputPoint {base : Word} (inv : Invocation base) (out : Arm64.State) : Point FieldElement :=
  pointAt out.mem (destination inv.cpu).base

structure Output {base : Word} (inv : Invocation base) (out : Arm64.State) : Prop where
  value : outputPoint inv out = calculate (inputPoint inv)
  reducedX : ValueAt out.mem (destination inv.cpu).base < prime
  reducedY : ValueAt out.mem ((destination inv.cpu).base + 32#64) < prime
  reducedZ : ValueAt out.mem ((destination inv.cpu).base + 64#64) < prime

theorem Output.doubles {base : Word} {inv : Invocation base} {out : Arm64.State} (h : Output inv out) :
    Doubles (inputPoint inv) (outputPoint inv out) := by
  rw [h.value]
  exact calculate_doubles _ _ _ inv.point

def instructionCount : Nat := 2313

structure TraceStages {base : Word} (inv : Invocation base)
    (trace : List InstructionObservation) (out : Arm64.State) : Prop where
  decompose : ∃ doubled calcTrace,
    CaptureState inv (runDecoded entry inv.cpu) (base + 116#64) ∧
    BodyWalk inv sites (runDecoded entry inv.cpu) calcTrace doubled ∧
    BodyState inv doubled (base + 476#64) ∧
    PublishState inv doubled (runDecoded publications doubled) (base + 548#64) ∧
    out = runDecoded unwind (runDecoded publications doubled) ∧
    trace = ((Crypto.HMACSHA256.ARM64.decodedEvents entry inv.cpu ++ calcTrace) ++
      Crypto.HMACSHA256.ARM64.decodedEvents publications doubled) ++
      Crypto.HMACSHA256.ARM64.decodedEvents unwind (runDecoded publications doubled)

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
  obtain ⟨map, computed, x, y, z⟩ := plan_values (inputPoint inv)
  rw [← exact_order] at computed
  obtain ⟨doubled, calcTrace, bodyRun, bodyCount, body, values, localsFrame, walk⟩ :=
    run_body inv sites (fun _ h => h) complete_body captured.body input computed
  have saved : SpillIntact inv.cpu doubled.mem := by
    intro p hp
    have apart := regionSlices_disjoint (stack inv.cpu) 0 288 288 96
      inv.stackValid (by decide) (by change 288 + 96 ≤ 384; decide)
    exact (localsFrame p (fun h => apart p ⟨h, hp⟩)).trans (captured.spilled p hp)
  let publishing := runDecoded publications doubled
  let storeTrace := Crypto.HMACSHA256.ARM64.decodedEvents publications doubled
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
  have decodedX : ValueAt out.mem (destination inv.cpu).base = slotValue inv.cpu doubled.mem .x3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vx]
  have decodedY : ValueAt out.mem ((destination inv.cpu).base + 32#64) = slotValue inv.cpu doubled.mem .y3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vy]
  have decodedZ : ValueAt out.mem ((destination inv.cpu).base + 64#64) = slotValue inv.cpu doubled.mem .z3 := by
    unfold slotValue ValueAt
    rw [sameMemory, vz]
  refine ⟨_, out, ⟨run, count, returned, ⟨?_, decodedX.symm ▸ xOut.1, decodedY.symm ▸ yOut.1, decodedZ.symm ▸ zOut.1⟩, ?_, ⟨doubled, calcTrace, captured, walk, body, published, rfl, rfl⟩⟩⟩
  · unfold outputPoint pointAt montgomeryPoint
    rw [decodedX, decodedY, decodedZ, xOut.2, yOut.2, zOut.2]
  · intro p hs ho
    rw [sameMemory]
    exact (published.frame p ho).trans (body.readonly p hs)

end Discv5.Imported.Secp256k1PointDouble.ARM64
