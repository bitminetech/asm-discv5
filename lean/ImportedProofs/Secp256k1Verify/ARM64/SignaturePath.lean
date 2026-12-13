import ImportedProofs.Secp256k1Verify.ARM64.RangeR
import ImportedProofs.Secp256k1Verify.ARM64.LoadS
import ImportedProofs.Secp256k1Verify.ARM64.StackSlots

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister)
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value digestValue digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_be_limbs_on)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint outputRegion wrapperScope)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure BodyFrame (s t : State) : Prop where
  saved : ∀ p, (spilled s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p
  external : ∀ p, ¬ (stack s).Contains p → t.mem.cells p = s.mem.cells p

theorem BodyFrame.transfer {s t u : State} (h : BodyFrame s t)
    (keep : ∀ p, (spilled s).Contains p ∨ ¬ (stack s).Contains p → u.mem.cells p = t.mem.cells p) :
    BodyFrame s u :=
  ⟨fun p hp => (keep p (.inl hp)).trans (h.saved p hp),
    fun p hp => (keep p (.inr hp)).trans (h.external p hp)⟩

theorem Entry.liftBodyFrame {s t : State} (h : Entry s)
    (cells : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
      t.mem.cells p = (frameMem s 96#64).cells p) : BodyFrame s t :=
  ⟨fun p hp => cells p (h.liftAvoidsSaved p hp), h.afterLiftCells cells⟩

theorem Entry.keyMemChange {s t u : State} (h : Entry s)
    (same : ∀ p, (outputRegion (liftState s)).Contains p → u.mem.cells p = t.mem.cells p) :
    returnedPoint (liftState s) u = returnedPoint (liftState s) t := by
  have valid : (outputRegion (liftState s)).Valid := by
    rw [h.liftPoint]
    exact regionSlice_valid _ 928 96 h.stackGrant.toReadable.valid (by decide : 928 + 96 ≤ 1856)
  have x := read_limbs_on valid same 0 (by decide : 0 + 32 ≤ 96)
  have y := read_limbs_on valid same 32 (by decide : 32 + 32 ≤ 96)
  have z := read_limbs_on valid same 64 (by decide : 64 + 32 ≤ 96)
  unfold returnedPoint Secp256k1LiftX.ARM64.LimbSlot.contents
  change ProjectivePoint.mk (readLimbs u.mem ((outputRegion (liftState s)).base + 0#64)).value
    (readLimbs u.mem ((outputRegion (liftState s)).base + 32#64)).value
    (readLimbs u.mem ((outputRegion (liftState s)).base + 64#64)).value = _
  rw [x, y, z]
  rfl

def inputS (s : State) : Nat :=
  readBigEndian (AES128GHASH.RV64.octets s.mem (s.readReg64 .x2 + 32#64) 32)

theorem inputS_words (s : State) : (digestWords s.mem (s.readReg64 .x2 + 32#64)).value = inputS s := by
  rw [digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, EthLib.Base.ByteOrder.ofBE_eq_foldl, readBigEndian, inputS]

structure SScan (s t : State) (point : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0xc0#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  pointers : WrapperPointers s t
  result : t.readReg64 .x23 = 0#64
  flag : t.readReg64 .x13 = anyLimb (loadedLimbs t)
  limbs : loadedLimbs t = digestWords s.mem (s.readReg64 .x2 + 32#64)
  savedR : (readLimbs t.mem (t.sp + 544#64)).value = inputR s
  key : returnedPoint (liftState s) t = montgomeryPoint point
  frame : BodyFrame s t

def hasReadSTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasRangeRTrace s before front ∧ before.pc = s.pc + 0x8c#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    before.readReg64 .x21 = s.readReg64 .x2 ∧
    trace = front ++ decodedEvents loadS before ∧ t = runDecoded loadS before

theorem Entry.read_s {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (positive : 0 < inputR s) (range : inputR s < order) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120048 ∧ SScan s t point ∧ hasReadSTrace s t events := by
  obtain ⟨events, s1, run, cost, pc, sp, live, pointers, flag, cells, limbs, pointValue, traced⟩ :=
    h.accept_r key positive range
  let s2 := runDecoded loadS s1
  have readable : FourWords s1 (s1.readReg64 .x21 + 32#64) := by
    rw [pointers.signature]
    exact four_words (readable_on h.signatureGrant (fun p hp =>
      h.afterLiftCells cells p (fun hs => h.stackSignature p ⟨hs, hp⟩))) 32 (by change 32 + 32 ≤ 64; decide)
  have scan : LoadS s1 s2 := load_s_effect s1 (h.localWrite run sp 544 (by decide)) readable
  have step := fragment loadS_checked pc (run.keeps_code (h.code .verify)) (scan.live.trans live)
  have atGate : s2.pc = s.pc + 0xc0#64 := by
    rw [scan.pc, pc, BitVec.add_assoc]
    rfl
  have byteFrame p (outside : ¬ (localSlot s 544 32).Contains p) : s2.mem.cells p = s1.mem.cells p := by
    rw [scan.memory]
    exact h.writeLocalFrame sp 544 (by decide) (loadedLimbs s1) p outside
  have frame : BodyFrame s s2 := (h.liftBodyFrame cells).transfer (fun p hp =>
    byteFrame p (fun overlap => by
      rcases hp with saved | outside
      · exact regionSlices_disjoint _ 1472 32 1760 96 h.stackGrant.toReadable.valid (by decide)
          (by decide : 1760 + 96 ≤ 1856) p ⟨overlap, spilled_slice s ▸ saved⟩
      · exact outside (h.localSlotInside 544 32 (by decide) p overlap)))
  have keyFrame p (inside : (outputRegion (liftState s)).Contains p) : s2.mem.cells p = s1.mem.cells p :=
    byteFrame p (fun overlap => regionSlices_disjoint _ 928 96 1472 32 h.stackGrant.toReadable.valid
      (by decide) (by decide : 1472 + 32 ≤ 1856) p ⟨h.liftPoint ▸ inside, overlap⟩)
  have sWord := read_be_limbs_on h.signatureGrant.valid
    (left := s2.mem) (right := s.mem)
    (fun p hp => frame.external p (fun hs => h.stackSignature p ⟨hs, hp⟩)) 32
    (by change 32 + 32 ≤ 64; decide)
  refine ⟨_, s2, run.append step, ?_, ⟨atGate, scan.stack.trans sp, scan.live.trans live,
    ⟨scan.hash.trans pointers.hash, scan.signature.trans pointers.signature,
      scan.output.trans pointers.output, scan.order.trans pointers.order⟩, scan.result.trans flag,
    scan.flag, ?_, ?_, (h.keyMemChange keyFrame).trans pointValue, frame⟩,
    ⟨s1, events, traced, pc, sp, live, pointers.signature, rfl, rfl⟩⟩
  · rw [List.length_append, decodedEvents_length]
    change events.length + 13 ≤ 120048
    omega
  · rw [scan.limbs, pointers.signature]
    exact sWord
  · rw [scan.stack, scan.memory, Crypto.P256.ModPow.ARM64.limbs_written, limbs, inputR_words]

theorem SScan.zero_test {s t : State} {point : ProjectivePoint} (scan : SScan s t point) :
    t.readReg64 .x13 = 0#64 ↔ inputS s = 0 := by
  rw [scan.flag, anyLimb_zero]
  have value : (loadedLimbs t).value = inputS s := by rw [scan.limbs, inputS_words]
  constructor
  · intro allZero
    rw [← value, allZero]
    rfl
  · intro zero
    exact zero_value _ (value.trans zero)

def hasZeroSTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasReadSTrace s before front ∧ before.pc = s.pc + 0xc0#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ [instructionObservation zeroS before] ∧ t = execute zeroS before

theorem Entry.reject_zero_s {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (positive : 0 < inputR s) (range : inputR s < order)
    (zero : inputS s = 0) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120059 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∃ before front tail, hasZeroSTrace s before front ∧ before.pc = s.pc + 0x2f8#64 ∧
        before.sp = s.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = s.readReg64 .x3 ∧
        PublishedTrace before out tail ∧ events = front ++ tail) := by
  obtain ⟨events, t, run, cost, scan, traced⟩ := h.read_s key positive range
  have gate := zeroS_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  have taken : execute zeroS t = t.setPC (s.pc + 0x2f8#64) := by
    rw [zero_s_step, if_pos (scan.zero_test.mpr zero), scan.pc, BitVec.add_assoc]
    rfl
  rw [taken] at gate
  obtain ⟨tail, out, execution, tailLength, returned, running, stack, status, result, saved, frame, published⟩ :=
    h.publishReturn (run.append gate) rfl scan.stack scan.live scan.pointers.output scan.frame.saved
      (fun p hp _ => scan.frame.external p hp)
  refine ⟨_, out, execution, ?_, returned, running, stack, status, result.trans scan.result, saved, frame,
    ⟨t.setPC (s.pc + 0x2f8#64), events ++ [instructionObservation zeroS t], tail,
      ⟨t, events, traced, scan.pc, scan.stack, scan.live, rfl, taken.symm⟩,
      rfl, scan.stack, scan.live, scan.pointers.output, published, rfl⟩⟩
  rw [List.length_append, List.length_append, tailLength]
  change events.length + 1 + 10 ≤ 120059
  omega

end Discv5.Imported.Secp256k1Verify.ARM64
