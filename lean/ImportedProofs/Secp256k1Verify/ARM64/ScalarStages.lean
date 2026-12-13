import ImportedProofs.Secp256k1Verify.ARM64.CallAdmission
import ImportedProofs.Secp256k1Verify.ARM64.PowerAdmission

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

inductive ScalarSlot
  | signatureR | signatureS | digest | inverse | scalarG | scalarQ | scratch | one | radixSquared
deriving DecidableEq, Repr

def ScalarSlot.offset : ScalarSlot → Nat
  | .signatureR => 544
  | .signatureS => 576
  | .digest => 608
  | .inverse => 640
  | .scalarG => 672
  | .scalarQ => 704
  | .scratch => 736
  | .one => 768
  | .radixSquared => 800

theorem ScalarSlot.fits (slot : ScalarSlot) : slot.offset + 32 ≤ 832 := by cases slot <;> decide

theorem ScalarSlot.separate {a b : ScalarSlot} (different : a ≠ b) :
    a.offset + 32 ≤ b.offset ∨ b.offset + 32 ≤ a.offset := by
  cases a <;> cases b <;> simp_all [offset]

def localScalar (s : State) (slot : ScalarSlot) : Nat :=
  (readLimbs s.mem (s.sp + BitVec.ofNat 64 slot.offset)).value

structure ScalarState (s t : State) (values : ScalarSlot → Nat) : Prop where
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  destination : t.readReg64 .x22 = s.readReg64 .x3
  modulus : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  locals : ∀ slot, localScalar t slot = values slot
  frame : BodyFrame s t

inductive ModularStep
  | encodeS | encodeHash | scaleHash | decodeU1 | encodeR | scaleR | decodeU2
deriving DecidableEq, Repr

def ModularStep.site : ModularStep → Site
  | .encodeS => .encodeS
  | .encodeHash => .encodeHash
  | .scaleHash => .scaleHash
  | .decodeU1 => .decodeU1
  | .encodeR => .encodeR
  | .scaleR => .scaleR
  | .decodeU2 => .decodeU2

def ModularStep.result : ModularStep → ScalarSlot
  | .encodeS | .encodeHash | .encodeR => .scratch
  | .scaleHash | .decodeU1 => .scalarG
  | .scaleR | .decodeU2 => .scalarQ

def ModularStep.left : ModularStep → ScalarSlot
  | .encodeS => .signatureS
  | .encodeHash => .digest
  | .scaleHash | .scaleR => .scratch
  | .decodeU1 => .scalarG
  | .decodeU2 => .scalarQ
  | .encodeR => .signatureR

def ModularStep.right : ModularStep → ScalarSlot
  | .encodeS | .encodeHash | .encodeR => .radixSquared
  | .scaleHash | .scaleR => .inverse
  | .decodeU1 | .decodeU2 => .one

theorem ModularStep.multiply_geometry (step : ModularStep) :
    step.site.child = .mul ∧ step.site.destination = step.result.offset ∧
      step.site.operand = step.left.offset ∧ step.site.other = step.right.offset := by
  cases step <;> decide

def ModularStep.update (step : ModularStep) (values : ScalarSlot → Nat) (slot : ScalarSlot) : Nat :=
  if slot = step.result then Crypto.P256.ModMul.referenceValue order (values step.left) (values step.right)
  else values slot

inductive ScalarCallTrace (initial : State) : Site → List InstructionObservation → Prop
  | multiply {site : Site} {s : State} {events : List InstructionObservation}
      (kind : site.child = .mul) (loc : s.pc = initial.pc + BitVec.ofNat 64 site.argumentOffset)
      (stack : s.sp = initial.sp - 928#64) (live : s.status = .Running)
      (modulus : s.readReg64 .x26 = initial.pc + BitVec.ofNat 64 orderRecordOffset)
      (trace : MultiplyTrace site initial.pc s events) : ScalarCallTrace initial site events
  | inverse {s : State} {events : List InstructionObservation}
      (loc : s.pc = initial.pc + 0x1cc#64) (stack : s.sp = initial.sp - 928#64)
      (live : s.status = .Running) (modulus : s.readReg64 .x26 = initial.pc + BitVec.ofNat 64 orderRecordOffset)
      (exponent : (readLimbs s.mem (s.pc + 0x120c#64)).value = order - 2)
      (trace : PowerTrace initial.pc s events) : ScalarCallTrace initial .inverse events

theorem Entry.modularStep {s t : State} {events : List InstructionObservation} {values : ScalarSlot → Nat}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t values)
    (step : ModularStep) (pc : t.pc = s.pc + BitVec.ofNat 64 step.site.argumentOffset)
    (rightReduced : values step.right < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 223 ∧
      out.pc = s.pc + BitVec.ofNat 64 (step.site.offset + 4) ∧
      ScalarState s out (step.update values) ∧
      (∀ p, ¬ (localSlot s step.result.offset 32).Contains p → out.mem.cells p = t.mem.cells p) ∧ ScalarCallTrace s step.site tail := by
  obtain ⟨kind, dest, left, right⟩ := step.multiply_geometry
  have readRight : (readLimbs t.mem (t.sp + BitVec.ofNat 64 step.site.other)).value < order := by
    rw [right]
    change localScalar t step.right < order
    rw [state.locals]
    exact rightReduced
  have operands := h.mulOperands _ kind run pc state.stack state.modulus state.frame readRight
  obtain ⟨tail, call, cost, computed, traced⟩ := step.site.multiply s.pc t kind pc state.live
    (run.keeps_code (h.code .verify)) (run.keeps_code (h.code orderMul)) operands
  let out := step.site.mulResult t
  obtain ⟨words, wrote⟩ := computed.memory
  rw [dest] at wrote
  have result : (readLimbs out.mem (out.sp + BitVec.ofNat 64 step.result.offset)).value =
      Crypto.P256.ModMul.referenceValue order (values step.left) (values step.right) := by
    rw [computed.stack, ← dest, computed.output]
    unfold Site.mulValue
    rw [state.modulus, h.orderAt state.frame, left, right]
    change Crypto.P256.ModMul.referenceValue order (localScalar t step.left) (localScalar t step.right) = _
    rw [state.locals, state.locals]
  have next : ScalarState s out (step.update values) := by
    refine ⟨computed.stack.trans state.stack, computed.live, computed.outPtr.trans state.destination,
      computed.orderPtr.trans state.modulus, ?_, state.frame.afterLocalStore h state.stack _ step.result.fits words wrote⟩
    intro slot
    by_cases eq : slot = step.result
    · subst slot
      rw [ModularStep.update, if_pos rfl]
      exact result
    · rw [ModularStep.update, if_neg eq]
      unfold localScalar
      rw [h.localWriteKeeps state.stack computed.stack _ _ step.result.fits slot.fits
        (ScalarSlot.separate (Ne.symm eq)) words wrote]
      exact state.locals slot
  exact ⟨tail, out, run.append call, cost, computed.pc, next, fun p hp => by
    rw [wrote]
    exact h.writeLocalFrame state.stack _ step.result.fits words p hp, .multiply kind pc state.stack state.live state.modulus traced⟩

def inverseUpdate (values : ScalarSlot → Nat) (slot : ScalarSlot) : Nat :=
  if slot = .inverse then Crypto.P256.ModPow.referenceValue order (values .scratch) (order - 2)
  else values slot

theorem Entry.modularInverse {s t : State} {events : List InstructionObservation} {values : ScalarSlot → Nat}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t values)
    (pc : t.pc = s.pc + 0x1cc#64) (reduced : values .scratch < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 115755 ∧
      out.pc = s.pc + 0x1e0#64 ∧ ScalarState s out (inverseUpdate values) ∧
      (∀ p, ¬ (Crypto.HMACSHA256.stackRegion t.sp 160).Contains p →
        ¬ (localSlot s 640 32).Contains p → out.mem.cells p = t.mem.cells p) ∧ ScalarCallTrace s .inverse tail := by
  have amount : (readLimbs t.mem (t.sp + 736#64)).value < order := by
    change localScalar t .scratch < order
    rwa [state.locals]
  obtain ⟨call, geometry, materialized⟩ :=
    h.powerAdmission run pc state.stack state.live state.modulus state.frame amount
  obtain ⟨tail, out, path, cost, effect, traced⟩ :=
    inverse_power pc state.live (run.keeps_code (h.code .verify)) call geometry materialized
  have work : Crypto.HMACSHA256.stackRegion t.sp 160 = regionSlice (stack s) 768 160 := by
    rw [state.stack]
    change (⟨s.sp - 928#64 - 160#64, 160⟩ : Crypto.Baseline.Region) =
      ⟨s.sp - 1856#64 + 768#64, 160⟩
    congr 1
    bv_omega
  have output : localSlot s 640 32 = ⟨t.sp + 640#64, 32⟩ := by
    have base := local_slot_base state.stack 640 32
    rw [show localSlot s 640 32 = ⟨(localSlot s 640 32).base, 32⟩ from rfl, base]
  have frame p (awayWork : ¬ (Crypto.HMACSHA256.stackRegion t.sp 160).Contains p)
      (awayOutput : ¬ (localSlot s 640 32).Contains p) : out.mem.cells p = t.mem.cells p :=
    effect.frame p awayWork (output ▸ awayOutput)
  have preserved : BodyFrame s out := state.frame.transfer (fun p hp =>
    frame p (fun inside => by
      rw [work] at inside
      rcases hp with saved | outside
      · exact regionSlices_disjoint _ 768 160 1760 96 h.stackGrant.toReadable.valid (by decide)
          (by decide : 1760 + 96 ≤ 1856) p ⟨inside, spilled_slice s ▸ saved⟩
      · exact outside (Crypto.HMACSHA256.regionSlice_inside _ 768 160 h.stackGrant.toReadable.valid
          (by decide : 768 + 160 ≤ 1856) p inside))
    (fun inside => by
      rcases hp with saved | outside
      · exact regionSlices_disjoint _ 1568 32 1760 96 h.stackGrant.toReadable.valid (by decide)
          (by decide : 1760 + 96 ≤ 1856) p ⟨inside, spilled_slice s ▸ saved⟩
      · exact outside (h.localSlotInside 640 32 (by decide) p inside)))
  have exp : (readLimbs t.mem (t.pc + 0x120c#64)).value = order - 2 := by
    rw [pc, BitVec.add_assoc]
    change (readLimbs t.mem (s.pc + BitVec.ofNat 64 inverseExponentOffset)).value = _
    exact (congrArg Words.value (read_limbs_on h.imageGrant.valid (h.linkedCells state.frame)
      inverseExponentOffset (by decide : inverseExponentOffset + 32 ≤ 0x1418))).trans h.inverseExponent
  refine ⟨tail, out, run.append path, cost, effect.pc, ⟨effect.stack.trans state.stack, effect.live,
    effect.outPtr.trans state.destination, effect.orderPtr.trans state.modulus, ?_, preserved⟩, frame, .inverse pc state.stack state.live state.modulus exp traced⟩
  intro slot
  by_cases eq : slot = .inverse
  · subst slot
    rw [inverseUpdate, if_pos rfl]
    unfold localScalar
    rw [effect.stack]
    change (readLimbs out.mem (t.sp + 640#64)).value = _
    rw [effect.output, inversePower, state.modulus, h.orderAt state.frame, exp]
    change Crypto.P256.ModPow.referenceValue order (localScalar t .scratch) (order - 2) = _
    rw [state.locals]
  · rw [inverseUpdate, if_neg eq]
    have unchanged p (hp : (localSlot s slot.offset 32).Contains p) : out.mem.cells p = t.mem.cells p :=
      frame p (fun hit => by
        have before : 768 + 160 ≤ 928 + slot.offset := by cases slot <;> decide
        exact regionSlices_disjoint _ 768 160 (928 + slot.offset) 32 h.stackGrant.toReadable.valid
          before (by have fit := slot.fits; change 928 + slot.offset + 32 ≤ 1856; omega) p ⟨work ▸ hit, hp⟩)
      (fun hit => by
        rcases ScalarSlot.separate (Ne.symm eq) with below | above
        · exact regionSlices_disjoint _ 1568 32 (928 + slot.offset) 32 h.stackGrant.toReadable.valid
            (by change 640 + 32 ≤ slot.offset at below; omega) (by have fit := slot.fits; change 928 + slot.offset + 32 ≤ 1856; omega) p ⟨hit, hp⟩
        · exact regionSlices_disjoint _ (928 + slot.offset) 32 1568 32 h.stackGrant.toReadable.valid
            (by change slot.offset + 32 ≤ 640 at above; omega) (by decide : 1568 + 32 ≤ 1856) p ⟨hp, hit⟩)
    have keeps := read_limbs_on (h.localSlotValid slot.offset 32 slot.fits) unchanged 0 (by change 0 + 32 ≤ 32; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, local_slot_base state.stack] at keeps
    unfold localScalar
    rw [effect.stack, keeps]
    exact state.locals slot

end Discv5.Imported.Secp256k1Verify.ARM64
