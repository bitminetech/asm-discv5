import Proofs.Discv5WakeupRISCV64Publication

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def reservation (p : Placement) (s : Machine) :=
  Discv5.Action.reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s) 24 6#64

/-- The returned pointer and deadline word match the wakeup reference in both
capacity branches. Header and frame publication are established separately. -/
theorem outcome {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) :
    (reservation p s = none → Gpr.read final .a0 = some 0#64) ∧
    (∀ record, reservation p s = some record →
      Gpr.read final .a0 = some (Discv5.Action.RISCV64.output p s) ∧
      readWord p final (Discv5.Action.RISCV64.output p s + 16#64) = nextDeadline p s (statePointer p s) ∧
      readWord p final (Discv5.Action.RISCV64.countField p s) = BitVec.ofNat 64 record.usedAfter ∧
      ∀ i < 16, (Discv5.Bucket.RISCV64.view p final).byteAt
        (Discv5.Action.RISCV64.output p s + BitVec.ofNat 64 i) = record.byte i) := by
  obtain ⟨values⟩ := saved_values data
  have aligned := target_even data
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  have runCompleted : Completed base s t ⟨_, actionTrace, body⟩ := .returned leading callee.pc action trailing finalPC
  obtain ⟨chosen, transcript, _, unique⟩ := completed_unique entry data values aligned
  obtain ⟨left, _⟩ := unique final trace completed
  obtain ⟨right, _⟩ := unique t _ runCompleted
  have same : final = t := left.trans right.symm
  rw [same]
  have inputs := call_inputs entry data values sp arg size ra memory
  have kindEq : Discv5.Action.RISCV64.argKind before = 6#64 := by
    unfold Discv5.Action.RISCV64.argKind
    change before.regs.get? .x11 = _ at kind
    rw [kind]; rfl
  have refEq : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) = reservation p s := by
    simp only [reservation, inputs.capacity, inputs.used, inputs.size, kindEq]
  have outputEq : Discv5.Action.RISCV64.output p before = Discv5.Action.RISCV64.output p s := by
    simp only [Discv5.Action.RISCV64.output, inputs.buffer, inputs.used]
  constructor
  · intro absent
    unfold Discv5.Action.RISCV64.Result at actionResult
    rw [refEq, absent] at actionResult
    have zero : result = 0#64 := Option.some.inj (outReg.symm.trans actionResult.1)
    simpa [zero] using finalResult
  · intro record present
    have originalResult := actionResult
    unfold Discv5.Action.RISCV64.Result at actionResult
    rw [refEq, present] at actionResult
    have outputBefore : result = Discv5.Action.RISCV64.output p before :=
      Option.some.inj (outReg.symm.trans actionResult.1)
    have eq : result = Discv5.Action.RISCV64.output p s := outputBefore.trans outputEq
    have space : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before := by
      by_cases fits : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before
      · exact fits
      · have no := fits
        have absent : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
          (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
          (Discv5.Action.RISCV64.argKind before) = none := by
          unfold Discv5.Action.reference
          change ¬ Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.capacity p before -
            Discv5.Action.bufferHeader - Discv5.Action.RISCV64.used p before at no
          simp [no]
        rw [refEq, present] at absent
        contradiction
    have nonzero : result ≠ 0#64 := by
      have own := Discv5.Action.RISCV64.buffer_valid callee
      have fit := Discv5.Action.RISCV64.allocation_fits callee space
      have sizeHeader := callee.requestHeader
      change (Discv5.Action.RISCV64.buffer p before).toNat + Discv5.Action.RISCV64.capacity p before ≤ 2^64 at own
      have outNat : (Discv5.Action.RISCV64.output p before).toNat =
          (Discv5.Action.RISCV64.buffer p before).toNat + (Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p before) := by
        unfold Discv5.Action.RISCV64.output
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p before < 2^64 by
            unfold Discv5.Action.actionHeader at sizeHeader; omega),
          Nat.mod_eq_of_lt (show (Discv5.Action.RISCV64.buffer p before).toNat +
            (Discv5.Action.bufferHeader + Discv5.Action.RISCV64.used p before) < 2^64 by
            unfold Discv5.Action.actionHeader at sizeHeader; omega)]
      intro zero
      have impossible := congrArg BitVec.toNat (outputBefore.symm.trans zero)
      rw [outNat] at impossible
      simp only [BitVec.toNat_zero] at impossible
      unfold Discv5.Action.bufferHeader at impossible
      omega
    have value := result_deadline entry callee
      (action_buffer_unchanged entry values memory data.contextValid arg data.header) inputs.size outReg
      (by unfold Discv5.Action.RISCV64.Result; rw [refEq, present]; exact actionResult) nonzero (patchMem nonzero)
    have fitRef := Discv5.Action.reference_fits (capacity := Discv5.Action.RISCV64.capacity p before)
      (used := Discv5.Action.RISCV64.used p before) (length := Discv5.Action.RISCV64.size before)
      (kind := Discv5.Action.RISCV64.argKind before) space
    rw [refEq, present, inputs.size, inputs.used, kindEq] at fitRef
    have recordEq := Option.some.inj fitRef
    have patch : t.mem = (Discv5.Bucket.RISCV64.patchWord after
        (p.physical (Discv5.Action.RISCV64.output p before + 16#64))
        (nextDeadline p s (statePointer p s))).mem := by
      simpa [outputBefore] using patchMem nonzero
    have published := published_header callee space inputs.size originalResult patch
    have countEq : Discv5.Action.RISCV64.countField p before = Discv5.Action.RISCV64.countField p s := by
      simp only [Discv5.Action.RISCV64.countField, inputs.buffer]
    constructor
    · simpa [eq] using finalResult
    constructor
    · simpa [eq] using value
    constructor
    · simpa [countEq, inputs.used, kindEq, recordEq] using published.1
    · intro i hi
      simpa [outputEq, inputs.used, kindEq, recordEq] using published.2 i hi

end Discv5.Wakeup.RISCV64
