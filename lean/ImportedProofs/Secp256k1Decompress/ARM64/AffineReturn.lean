import ImportedProofs.Secp256k1Decompress.ARM64.AffineEntry
import ImportedProofs.Secp256k1PointAffine.ARM64.Baseline
import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem decodedEvents)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1LiftX (ProjectivePoint liftX)
open Secp256k1PointAffine.ARM64 (callInput callStack callOutput)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow idle)
open Secp256k1PointAffine.ARM64 (WrapperEntry executionScope outputAffine inputAffine trace_length)

private theorem borrow_self (scope : BorrowScope) : ChildBorrow scope scope :=
  ⟨fun _ held => held, fun _ held => held⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem affine_child_return {base : Word} {u : State}
    (admissible : WrapperEntry u) (pc : u.pc = base + 0x1430#64) :
    ∃ events out, LinkedExecution (images base) u events out ∧ events.length ≤ 116670 ∧
      out.status = .Running ∧ out.sp = u.sp ∧ out.pc = u.readReg64 .lr ∧
      out.readReg64 .x20 = u.readReg64 .x20 ∧ outputAffine u out = inputAffine u ∧
      (∀ p, ¬ (executionScope u).exclusive p → out.mem.cells p = u.mem.cells p) ∧
      LinkedSchedule (Secp256k1PointAffine.ARM64.images u.pc) (idle (executionScope u)) 0 u events out := by
  obtain ⟨stages⟩ := admissible.view.functionalStages
  obtain ⟨out, scheduled, access, abi, _, output, _⟩ :=
    admissible.scheduledStages (borrow_self _) (idle _) 0 stages
  have execution := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled abi.live
  have run : LinkedExecution (images base) u
      (Secp256k1PointAffine.ARM64.trace admissible.view.prefix stages.first.out) out := by
    apply affine_replay
    simpa only [pc] using execution
  have destination := abi.preserved (⟨3, by decide⟩ : Fin 12)
  change out.readReg64 .x20 = u.readReg64 .x20 at destination
  exact ⟨_, out, run, trace_length _ _, abi.live, abi.stack, abi.pc, destination, output,
    serial_frame execution _ access, scheduled⟩

def affinePrefixEvents (t : State) : List InstructionObservation :=
  decodedEvents prepareAffine t ++ [instructionObservation affineBranch (runDecoded prepareAffine t)]

def hasAffineTrace (s out : State) (trace : List InstructionObservation) : Prop :=
  ∃ before frontTrace after,
    hasDispatchTrace s before frontTrace ∧ trace = (frontTrace ++ affinePrefixEvents before) ++ after ∧
    before.pc = s.pc + 0x38#64 ∧ before.sp = s.sp - 256#64 ∧ before.status = .Running ∧
    before.readReg64 .x0 = 0#64 ∧ WrapperEntry (affineState before) ∧
    LinkedSchedule (Secp256k1PointAffine.ARM64.images (affineState before).pc)
      (idle (executionScope (affineState before))) 0 (affineState before) after out

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.replay_accepted {s : State} {point : ProjectivePoint} (h : Entry s)
    (accepted : liftX (inputTag s) (inputX s) = some point)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ hasAffineTrace s out events ∧
      events.length ≤ 236687 ∧
      out.status = .Running ∧ out.sp = s.sp - 256#64 ∧ out.pc = s.pc + 0x44#64 ∧
      out.readReg64 .x20 = s.readReg64 .x1 ∧
      (readLimbs out.mem (out.sp + 96#64)).value = point.x ∧
      (readLimbs out.mem (out.sp + 128#64)).value = point.y ∧
      (∀ p, (spilled s).Contains p → out.mem.cells p = (frameMem s 96#64).cells p) ∧
      (∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, t, run, cost, sp, live, dst, memory, traced, outcome⟩ := h.replay_dispatch
  rw [accepted] at outcome
  obtain ⟨pc, zero, lifted⟩ := outcome
  obtain ⟨field, inverse, one, exponent⟩ := h.affineConstants memory inverseExponent
  let u := affineState t
  have prepared := prepare_affine t
  have regions := affine_regions pc sp
  have admission := h.affineAdmission run pc sp live lifted field
    (by rw [show (regionSlice (linked s) 0x19f8 72).base + 32#64 = s.pc + 0x1a18#64 by
      change (s.pc + 0x19f8#64) + 32#64 = _
      rw [BitVec.add_assoc]
      rfl]; exact inverse)
    (by rw [show (regionSlice (linked s) 0x19f8 72).base + 40#64 = s.pc + 0x1a20#64 by
      change (s.pc + 0x19f8#64) + 40#64 = _
      rw [BitVec.add_assoc]
      rfl]; exact one) exponent
  have jump := replay_affine_call pc (run.keeps_code (h.code .decompress)) live
  have base : u.pc = s.pc + 0x1430#64 := by
    rw [show u.pc = t.pc + 0x13f8#64 from prepared.pc, pc, BitVec.add_assoc]
    rfl
  obtain ⟨childEvents, out, child, childCost, outLive, outSP, outPC, outDst, result, written, scheduled⟩ :=
    affine_child_return admission base
  have ret : out.pc = s.pc + 0x44#64 := by
    rw [outPC, show u.readReg64 .lr = t.pc + 12#64 from prepared.lr, pc, BitVec.add_assoc]
    rfl
  have spKept : out.sp = t.sp := outSP.trans prepared.stack
  have cost : ((events ++ (Crypto.HMACSHA256.ARM64.decodedEvents prepareAffine t ++
      [instructionObservation affineBranch (runDecoded prepareAffine t)])) ++ childEvents).length ≤
      236687 := by
    simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    change events.length + (2 + 1) + childEvents.length ≤ 236687
    omega
  obtain ⟨x, y, z⟩ := h.affinePoint sp lifted
  have coordinates : outputAffine u out = (point.x, point.y) := by
    rw [result]
    unfold inputAffine
    change Secp256k1PointAffine.affine (readLimbs u.mem (callInput u).base).value
      (readLimbs u.mem ((callInput u).base + 32#64)).value
      (readLimbs u.mem ((callInput u).base + 64#64)).value = _
    rw [x, y, z]
    exact affine_normalizes accepted
  change ((readLimbs out.mem (u.readReg64 .x0)).value,
    (readLimbs out.mem (u.readReg64 .x0 + 32#64)).value) = _ at coordinates
  rw [show u.readReg64 .x0 = t.sp + 96#64 from prepared.output, ← spKept,
    BitVec.add_assoc, show 96#64 + 32#64 = 128#64 from rfl] at coordinates
  have frame p (outside : ¬ (executionScope u).exclusive p) :
      out.mem.cells p = t.mem.cells p :=
    (written p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) prepared.memory)
  refine ⟨_, out, (run.append jump).append child,
    ⟨t, events, childEvents, traced, rfl, pc, sp, live, zero, admission, scheduled⟩, cost, outLive, spKept.trans sp, ret,
    outDst.trans (prepared.destination.trans dst), congrArg Prod.fst coordinates,
    congrArg Prod.snd coordinates, ?_, ?_⟩
  · intro p hp
    have saved := spilled_slice s ▸ hp
    have outside : ¬ (executionScope u).exclusive p := by
      intro hit
      rcases hit with localStack | result
      · exact regionSlices_disjoint _ 128 320 608 96 h.stackGrant.toReadable.valid
          (by decide) (by change 608 + 96 ≤ 704; decide) p ⟨regions.frame ▸ localStack, saved⟩
      · exact regionSlices_disjoint _ 544 64 608 96 h.stackGrant.toReadable.valid
          (by decide) (by change 608 + 96 ≤ 704; decide) p ⟨regions.result ▸ result, saved⟩
    exact (frame p outside).trans (memory p (h.liftAvoidsSaved p hp))
  · intro p hp
    have outside : ¬ (executionScope u).exclusive p := by
      intro hit
      apply hp
      rcases hit with localStack | result
      · exact regionSlice_inside _ 128 320 h.stackGrant.toReadable.valid
          (by change 128 + 320 ≤ 704; decide) p (regions.frame ▸ localStack)
      · exact regionSlice_inside _ 544 64 h.stackGrant.toReadable.valid
          (by change 544 + 64 ≤ 704; decide) p (regions.result ▸ result)
    exact (frame p outside).trans ((memory p (h.liftAvoidsOutsideStack p hp)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) h.liftRegisters.memory).symm.trans
        (h.liftMemoryOutsideStack p hp)))

end Discv5.Imported.Secp256k1Decompress.ARM64
