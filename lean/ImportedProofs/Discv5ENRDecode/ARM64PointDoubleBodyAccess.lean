import ImportedProofs.Discv5ENRDecode.ARM64PointFieldAccess
import ImportedProofs.Secp256k1PointDouble.ARM64.Functional

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1PointDouble
open Discv5.Imported.Secp256k1PointDouble.ARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private def operandSlot : Operand → Option Nat
  | .localSlot slot => some slot.offset
  | .b3 => none

private def fieldOrder (slots : List Nat) : List (Stage × Nat) → Bool
  | [] => true
  | (stage, _) :: rest => pointStageSlots slots (operandSlot stage.left) (operandSlot stage.right) &&
      fieldOrder (stage.result.offset :: slots) rest

private def resultingSlots (slots : List Nat) : List (Stage × Nat) → List Nat
  | [] => slots
  | (stage, _) :: rest => resultingSlots (stage.result.offset :: slots) rest

private theorem pointDoubleOperand {base : BitVec 64} {inv : Invocation base} {t : State} {pc : BitVec 64}
    (before : BodyState inv t pc) (op : Operand) (slots : List Nat)
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (present : (operandSlot op).elim true (slots.contains ·) = true)
    (localReady : ∀ off ∈ slots, availableSpan paint known ((stack inv.cpu).base + BitVec.ofNat 64 off) 32)
    (b3Ready : availableSpan paint known (b3 base).base 32) :
    availableSpan paint known (operandPointer t op) 32 := by
  cases op with
  | localSlot slot =>
    unfold operandPointer
    rw [before.stackAt]
    exact localReady slot.offset (List.contains_iff_mem.mp present)
  | b3 =>
    unfold operandPointer
    rw [before.b3At]
    exact b3Ready

private theorem pointDoubleStage {base : BitVec 64} {inv : Invocation base} {t : State} {stage : Stage} {offset : Nat}
    (before : BodyState inv t (base + BitVec.ofNat 64 (offset - 16))) (slots : List Nat)
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (operands : pointStageSlots slots (operandSlot stage.left) (operandSlot stage.right) = true)
    (localReady : ∀ off ∈ slots, availableSpan paint known ((stack inv.cpu).base + BitVec.ofNat 64 off) 32)
    (table : availableSpan paint known (modulus base).base 40)
    (b3Ready : availableSpan paint known (b3 base).base 32) :
    ReplayReady paint known ((stageEvents stage offset t).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((stageEvents stage offset t).map observationAccesses)
      ((stack inv.cpu).base + BitVec.ofNat 64 stage.result.offset + BitVec.ofNat 64 i) := by
  let opening := decodedEvents (arguments stage) t ++
    [instructionObservation (call stage offset) (runDecoded (arguments stage) t)]
  let child := called stage offset t
  have prefixReady : ReplayReady paint known (opening.map observationAccesses) := by
    apply keccakReadyNoReads
    intro e inOpening
    rcases List.mem_append.mp inOpening with args | jump
    · exact wrapperNoRead_events (ops := arguments stage) (by
        rcases stage with ⟨_, _, a, b⟩
        cases a <;> cases b <;> rfl) _ e args
    · obtain rfl := List.mem_singleton.mp jump
      exact wrapperNoRead_instruction (op := call stage offset) rfl _
  simp only [pointStageSlots, Bool.and_eq_true] at operands
  obtain ⟨hasLeft, hasRight⟩ := operands
  have regs := arguments_effect stage t
  have left : availableSpan paint known (child.readReg64 .x1) 32 := by
    change availableSpan paint known ((runDecoded (arguments stage) t).readReg64 .x1) 32
    rw [regs.left]
    exact pointDoubleOperand before stage.left slots hasLeft localReady b3Ready
  have right : availableSpan paint known (child.readReg64 .x2) 32 := by
    change availableSpan paint known ((runDecoded (arguments stage) t).readReg64 .x2) 32
    rw [regs.right]
    exact pointDoubleOperand before stage.right slots hasRight localReady b3Ready
  have constants : availableSpan paint known (child.readReg64 .x3) 40 := by
    change availableSpan paint known ((runDecoded (arguments stage) t).readReg64 .x3) 40
    rw [regs.modulus, before.modulusAt]
    exact table
  obtain ⟨ready, wrote⟩ := projectiveFieldAccess (op := stage.operation) prefixReady left right constants
  refine ⟨ready, ?_⟩
  have dst : child.readReg64 .x0 = (stack inv.cpu).base + BitVec.ofNat 64 stage.result.offset := by
    change (runDecoded (arguments stage) t).readReg64 .x0 = _
    rw [regs.output, before.stackAt]
  rwa [dst] at wrote

private theorem pointDoubleBody {base : BitVec 64} {inv : Invocation base}
    {plan : List (Stage × Nat)} {s out : State} {events : List InstructionObservation}
    (walk : BodyWalk inv plan s events out) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (slots : List Nat) (order : fieldOrder slots plan = true)
    (initialized : ∀ off ∈ slots, availableSpan paint known ((stack inv.cpu).base + BitVec.ofNat 64 off) 32)
    (table : availableSpan paint known (modulus base).base 40)
    (b3Ready : availableSpan paint known (b3 base).base 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ off ∈ resultingSlots slots plan, availableSpan paint (replayWritten known (events.map observationAccesses))
      ((stack inv.cpu).base + BitVec.ofNat 64 off) 32 := by
  induction walk generalizing known slots with
  | nil => exact ⟨True.intro, initialized⟩
  | @cons stage offset rest t out following site before effect tail ih =>
    simp only [fieldOrder, Bool.and_eq_true] at order
    obtain ⟨ready, wrote⟩ := pointDoubleStage before slots order.1 initialized table b3Ready
    let later := replayWritten known ((stageEvents stage offset t).map observationAccesses)
    have knownAfter : ∀ off ∈ stage.result.offset :: slots, availableSpan paint later
        ((stack inv.cpu).base + BitVec.ofNat 64 off) 32 := by
      intro off member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact fun i small _ => wrote i small
      · exact availableSpan_after (initialized off earlier) _
    obtain ⟨tailReady, final⟩ := ih later (stage.result.offset :: slots) order.2 knownAfter
      (availableSpan_after table _) (availableSpan_after b3Ready _)
    rw [List.map_append, replayReady_append, replayWritten_append]
    exact ⟨⟨ready, tailReady⟩, final⟩

theorem pointDoubleBodyReady {base : BitVec 64} {inv : Invocation base}
    {s out : State} {events : List InstructionObservation}
    (walk : BodyWalk inv sites s events out) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (initialized : ∀ off ∈ [0, 32, 64], availableSpan paint known
      ((stack inv.cpu).base + BitVec.ofNat 64 off) 32)
    (table : availableSpan paint known (modulus base).base 40)
    (b3Ready : availableSpan paint known (b3 base).base 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ off ∈ [192, 224, 256], availableSpan paint (replayWritten known (events.map observationAccesses))
      ((stack inv.cpu).base + BitVec.ofNat 64 off) 32 := by
  obtain ⟨ready, final⟩ := pointDoubleBody walk paint known _ (by decide +kernel) initialized table b3Ready
  exact ⟨ready, fun off member => final off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide +kernel)⟩

end Discv5.ENRDecode.ARM64
