import ImportedProofs.Secp256k1Verify.ARM64.RangeS

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem Entry.reject_signature {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (invalid : signatureAllowed (inputR s) (inputS s) = false) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120067 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) := by
  by_cases zr : inputR s = 0
  · obtain ⟨events, out, run, cost, pc, live, sp, status, output, saved, frame, _⟩ := h.reject_zero_r key zr
    exact ⟨events, out, run, by omega, pc, live, sp, status, output, saved, frame⟩
  by_cases hr : order ≤ inputR s
  · obtain ⟨events, out, run, cost, pc, live, sp, status, output, saved, frame, _⟩ := h.reject_range_r key hr
    exact ⟨events, out, run, by omega, pc, live, sp, status, output, saved, frame⟩
  have positive : 0 < inputR s := by omega
  have range : inputR s < order := by omega
  by_cases zs : inputS s = 0
  · obtain ⟨events, out, run, cost, pc, live, sp, status, output, saved, frame, _⟩ := h.reject_zero_s key positive range zs
    exact ⟨events, out, run, by omega, pc, live, sp, status, output, saved, frame⟩
  have bad : halfOrder < inputS s := by
    by_contra! le
    have l : halfOrder < order := by decide +kernel
    have admitted := (signatureAllowed_iff _ _).mpr ⟨positive, range, Nat.pos_of_ne_zero zs, le.trans_lt l, le⟩
    rw [invalid] at admitted
    contradiction
  obtain ⟨events, out, run, cost, pc, live, sp, status, output, saved, frame, _⟩ :=
    h.reject_range_s key positive range bad
  exact ⟨events, out, run, cost, pc, live, sp, status, output, saved, frame⟩

structure AdmittedScalars (s t : State) (point : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0xf0#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  pointers : WrapperPointers s t
  savedR : (readLimbs t.mem (t.sp + 544#64)).value = inputR s
  savedS : (readLimbs t.mem (t.sp + 576#64)).value = inputS s
  key : returnedPoint (liftState s) t = montgomeryPoint point
  frame : BodyFrame s t

theorem saveS_checked : Crypto.Poly1305.ARM64.checkStraightLine image 0xe4 (storeScalar 576) = true :=
  by decide +kernel

def hasAcceptedSignatureTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasRangeSTrace s before front ∧ before.pc = s.pc + 0xe4#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ decodedEvents (storeScalar 576) before ∧
    t = runDecoded (storeScalar 576) before

theorem Entry.accept_signature {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (valid : signatureAllowed (inputR s) (inputS s) = true) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120060 ∧
      AdmittedScalars s t point ∧ hasAcceptedSignatureTrace s t events := by
  obtain ⟨positive, range, sp, _, sh⟩ := (signatureAllowed_iff _ _).mp valid
  obtain ⟨events, t, run, cost, scan, traced⟩ := h.compare_s key positive range (Nat.ne_of_gt sp)
  have gate := rangeS_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  let u := t.advancePC
  have skip : execute rangeS t = u := by
    rw [range_s_step, if_neg (fun e => Nat.not_lt.mpr sh (scan.reject.mp e))]
  rw [skip] at gate
  have front := run.append gate
  have atSave : u.pc = s.pc + 0xe4#64 := by
    change t.pc + 4#64 = _
    rw [scan.pc, BitVec.add_assoc]
    rfl
  let v := runDecoded (storeScalar 576) u
  have save : StoredScalar u v 576 := store_scalar u 576 (by decide) (h.localWrite front scan.stack 576 (by decide))
  have step := fragment saveS_checked atSave (front.keeps_code (h.code .verify)) (save.live.trans scan.live)
  have cells p (away : ¬ (localSlot s 576 32).Contains p) : v.mem.cells p = u.mem.cells p := by
    rw [save.memory]
    exact h.writeLocalFrame scan.stack 576 (by decide) (loadedLimbs u) p away
  have frame : BodyFrame s v := scan.frame.transfer (fun p hp => cells p (fun overlap => by
    rcases hp with spill | external
    · exact Crypto.HMACSHA256.regionSlices_disjoint _ 1504 32 1760 96 h.stackGrant.toReadable.valid
        (by decide) (by decide : 1760 + 96 ≤ 1856) p ⟨overlap, spilled_slice s ▸ spill⟩
    · exact external (h.localSlotInside 576 32 (by decide) p overlap)))
  have keyFrame p (hp : (Secp256k1LiftX.ARM64.outputRegion (liftState s)).Contains p) :
      v.mem.cells p = u.mem.cells p :=
    cells p (fun overlap => Crypto.HMACSHA256.regionSlices_disjoint _ 928 96 1504 32
      h.stackGrant.toReadable.valid (by decide) (by decide : 1504 + 32 ≤ 1856) p ⟨h.liftPoint ▸ hp, overlap⟩)
  have rp := local_slot_base (s := s) (t := u) scan.stack 544 32
  have rFrame p (hp : (localSlot s 544 32).Contains p) : v.mem.cells p = u.mem.cells p :=
    cells p (fun overlap => Crypto.HMACSHA256.regionSlices_disjoint _ 1472 32 1504 32
      h.stackGrant.toReadable.valid (by decide) (by decide : 1504 + 32 ≤ 1856) p ⟨hp, overlap⟩)
  have rKeep := Crypto.P256.PointLoad.read_limbs_on (h.localSlotValid 544 32 (by decide)) rFrame 0
    (by change 0 + 32 ≤ 32; decide)
  have rValue : (readLimbs v.mem (v.sp + 544#64)).value = inputR s := by
    rw [save.stack, ← rp]
    rw [BitVec.add_zero] at rKeep
    rw [rKeep, rp]
    exact scan.savedR
  have sValue : (readLimbs v.mem (v.sp + 576#64)).value = inputS s := by
    rw [save.stack, save.memory, Crypto.P256.ModPow.ARM64.limbs_written]
    change (loadedLimbs t).value = inputS s
    rw [scan.limbs, inputS_words]
  refine ⟨_, v, front.append step, ?_, ⟨?_, save.stack.trans scan.stack, save.live.trans scan.live,
    ⟨save.hash.trans scan.pointers.hash, save.signature.trans scan.pointers.signature,
     save.output.trans scan.pointers.output, save.order.trans scan.pointers.order⟩, rValue, sValue,
    (h.keyMemChange keyFrame).trans scan.key, frame⟩,
    ⟨u, _, ⟨t, events, traced, scan.pc, scan.stack, scan.live, rfl, skip.symm⟩,
      atSave, scan.stack, scan.live, rfl, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length]
    change events.length + 1 + 3 ≤ 120060
    omega
  · rw [save.pc, atSave, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.ARM64
