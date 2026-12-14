import ImportedProofs.Discv5ENRDecode.ARM64AffineSuffixAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.MessageDecrypt.ARM64 (idle)
open Discv5.Imported.Secp256k1PointAffine.ARM64

attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.trace productEvents
attribute [local irreducible] trace prefixEvents WrapperEntry.prefix

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem affineTraceReady {s : State} {scope : Crypto.Baseline.BorrowScope} {path : Prefix s scope}
    (first : PrefixReplay path) (exitGrants : ExitGrants (exitEntry first.out))
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (point : availableSpan paint known (s.readReg64 .x1) 96)
    (table : availableSpan paint known (s.pc + BitVec.ofNat 64 modulusOffset) 72)
    (exponent : availableSpan paint known (s.pc + BitVec.ofNat 64 exponentOffset) 32) :
    ReplayReady paint known ((trace path first.out).map observationAccesses) ∧
    ∀ i < 64, replayWritten known ((trace path first.out).map observationAccesses)
      (s.readReg64 .x0 + BitVec.ofNat 64 i) := by
  let opened := decodedEvents entry s
  let jump := [instructionObservation exponentiateCall (entryState s)]
  let head := opened ++ jump
  let child := path.power.trace
  let front := head ++ child
  let afterHead := replayWritten known (head.map observationAccesses)
  let afterFront := replayWritten known (front.map observationAccesses)
  have regs := path.invocation_registers
  have entryFacts := affineEntryReady s path.grants paint known
  have jumped : ReplayReady paint known (head.map observationAccesses) := by
    change ReplayReady paint known ((opened ++ jump).map observationAccesses)
    rw [List.map_append, replayReady_append]
    refine ⟨entryFacts.1, keccakReadyNoReads ?_⟩
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact wrapperNoRead_instruction (op := exponentiateCall) (by decide) _
  have powInput : availableSpan paint afterHead (path.power.cpu.readReg64 .x1) 32 := by
    rw [regs.pointZ]
    exact availableSpan_after (availableSpan_slice point 64 32 (by decide)) _
  have powExponent : availableSpan paint afterHead (path.power.cpu.readReg64 .x2) 32 := by
    rw [regs.exponent]
    exact availableSpan_after exponent _
  have powTable : availableSpan paint afterHead (path.power.cpu.readReg64 .x3) 72 := by
    rw [regs.modulus]
    exact availableSpan_after table _
  obtain ⟨childReady, storedInverse⟩ := powInvocationReady path.power paint afterHead powInput powExponent powTable
  have inverse : availableSpan paint afterFront (localStack s) 32 := by
    intro i small _
    change replayWritten known ((head ++ child).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact regs.result ▸ storedInverse i small
  have one : availableSpan paint afterFront (oneAddress s) 32 := by
    intro i small _
    exact knownFromEarlier (first := opened) (all := front)
      (fun e member => List.mem_append_left child (List.mem_append_left jump member)) (entryFacts.2 i small)
  have x : availableSpan paint afterFront (s.readReg64 .x1) 32 :=
    fun i small => availableSpan_after point _ i (by omega)
  have y : availableSpan paint afterFront (s.readReg64 .x1 + 32#64) 32 :=
    availableSpan_after (availableSpan_slice point 32 32 (by decide)) _
  have table40 : availableSpan paint afterFront (s.pc + BitVec.ofNat 64 modulusOffset) 40 :=
    fun i small => availableSpan_after table _ i (by omega)
  have saved : ∀ e ∈ Crypto.HMACSHA256.ARM64.frameEnterEvents s.pc s.sp 96#64, e ∈ front := by
    intro e member
    exact List.mem_append_left child (List.mem_append_left jump (affineEntrySaves path.grants e member))
  obtain ⟨suffix, writes⟩ := affineSuffixReady first.registers exitGrants front saved
    paint known x y inverse one table40
  let next := first.out
  let tail := productEvents .xProduct next ++ productEvents .xDecode (xDecodeEntry next) ++
    productEvents .yProduct (yProductEntry next) ++ productEvents .yDecode (yDecodeEntry next) ++
    decodedEvents exit (exitEntry next)
  have join : trace path next = front ++ tail := by
    unfold trace prefixEvents tail front head opened jump child
    simp only [List.append_assoc]
  have prefixReady : ReplayReady paint known (front.map observationAccesses) := by
    change ReplayReady paint known ((head ++ child).map observationAccesses)
    rw [List.map_append, replayReady_append]
    exact ⟨jumped, childReady⟩
  have allReady : ReplayReady paint known ((front ++ tail).map observationAccesses) := by
    rw [List.map_append, replayReady_append]
    exact ⟨prefixReady, suffix⟩
  exact join.symm ▸ ⟨allReady, writes⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem affineRetirementReady {s out : State} {events : List InstructionObservation}
    (h : WrapperEntry s)
    (path : LinkedSchedule (images s.pc) (idle (executionScope s)) 0 s events out)
    (returned : out.pc = s.readReg64 .lr) (live : out.status = .Running)
    (outside : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (point : availableSpan paint known (s.readReg64 .x1) 96)
    (table : availableSpan paint known (s.pc + BitVec.ofNat 64 modulusOffset) 72)
    (exponent : availableSpan paint known (s.pc + BitVec.ofNat 64 exponentOffset) 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 64, replayWritten known (events.map observationAccesses) (s.readReg64 .x0 + BitVec.ofNat 64 i) := by
  obtain ⟨stages⟩ := h.view.functionalStages
  obtain ⟨final, scheduled, _, abi, _, _, _⟩ := h.scheduledStages ⟨fun _ a => a, fun _ a => a⟩ (idle _) 0 stages
  have replay := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution path live
  have standard := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled abi.live
  obtain ⟨same, _⟩ := linkedReturnUnique replay standard returned abi.pc outside
  rw [same]
  exact affineTraceReady stages.first stages.exitGrants paint known point table exponent

end Discv5.ENRDecode.ARM64
