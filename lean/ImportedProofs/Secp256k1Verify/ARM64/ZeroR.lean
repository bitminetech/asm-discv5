import ImportedProofs.Secp256k1Verify.ARM64.SignatureMemory
import ImportedProofs.Secp256k1Verify.ARM64.Publish

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value digestValue digestAt)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

def inputR (s : State) : Nat :=
  readBigEndian (AES128GHASH.RV64.octets s.mem (s.readReg64 .x2) 32)

theorem inputR_words (s : State) : (digestWords s.mem (s.readReg64 .x2)).value = inputR s := by
  rw [digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, EthLib.Base.ByteOrder.ofBE_eq_foldl, readBigEndian, inputR]

theorem zero_value (w : Crypto.P256.ModAdd.Words) (zero : w.value = 0) :
    w = ⟨0#64, 0#64, 0#64, 0#64⟩ := by
  rcases w with ⟨a, b, c, d⟩
  change a.toNat + Crypto.P256.ModAdd.B * b.toNat + Crypto.P256.ModAdd.B ^ 2 * c.toNat +
    Crypto.P256.ModAdd.B ^ 3 * d.toNat = 0 at zero
  simp only [Crypto.P256.ModAdd.B] at zero
  congr <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_zero] <;> omega

def hasReadRTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ start front, hasDispatchTrace s start front ∧ start.pc = s.pc + 0x44#64 ∧
    start.sp = s.sp - 928#64 ∧ start.status = .Running ∧ start.readReg64 .x0 = 0#64 ∧
    WrapperPointers s start ∧ trace = front ++ decodedEvents loadR start ∧
    t = runDecoded loadR start

theorem Entry.read_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120027 ∧
      t.pc = s.pc + 0x6c#64 ∧ t.sp = s.sp - 928#64 ∧ t.status = .Running ∧
      WrapperPointers s t ∧ t.readReg64 .x23 = 0#64 ∧
      (∀ p, ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p →
        t.mem.cells p = (frameMem s 96#64).cells p) ∧
      loadedLimbs t = digestWords s.mem (s.readReg64 .x2) ∧
      t.readReg64 .x13 = anyLimb (loadedLimbs t) ∧
      returnedPoint (liftState s) t = montgomeryPoint point ∧ hasReadRTrace s t events := by
  obtain ⟨events, u, run, bound, stack, live, pointers, cells, traced, outcome⟩ := h.replay_dispatch
  simp only [key] at outcome
  have same p (inside : (signature s).Contains p) : u.mem.cells p = s.mem.cells p :=
    h.afterLiftCells cells p (fun privateByte => h.stackSignature p ⟨privateByte, inside⟩)
  have access := four_words (readable_on h.signatureGrant same) 0 (by change 0 + 32 ≤ 64; decide)
  have permission : FourWords u (u.readReg64 .x21) := by
    rw [pointers.signature]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using access
  let mid := runDecoded loadR u
  have scan : LoadR u mid := load_r_effect u permission
  have phase : LinkedExecution (images s.pc) u (decodedEvents loadR u) mid :=
    fragment loadR_checked outcome.1 (run.keeps_code (h.code .verify)) (scan.live.trans live)
  have pc : mid.pc = s.pc + 0x6c#64 := by
    rw [scan.pc, outcome.1, BitVec.add_assoc]
    rfl
  have read := read_be_limbs_on h.signatureGrant.valid same 0 (by change 0 + 32 ≤ 64; decide)
  have limbs : loadedLimbs mid = digestWords s.mem (s.readReg64 .x2) := by
    rw [scan.limbs, pointers.signature]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read
  have cost : (events ++ decodedEvents loadR u).length ≤ 120027 := by
    rw [List.length_append, decodedEvents_length]
    change events.length + 10 ≤ 120027
    omega
  refine ⟨_, mid, run.append phase, cost, pc, scan.stack.trans stack, scan.live.trans live,
    ⟨scan.hash.trans pointers.hash, scan.signature.trans pointers.signature,
      scan.output.trans pointers.output, scan.order.trans pointers.order⟩, scan.result,
    fun p hp => ?_, limbs, scan.flag, ?_,
    ⟨u, events, traced, outcome.1, stack, live, outcome.2.1, pointers, rfl, rfl⟩⟩
  · rw [scan.memory]
    exact cells p hp
  · unfold returnedPoint Secp256k1LiftX.ARM64.LimbSlot.contents
    rw [scan.memory]
    exact outcome.2.2

def hasZeroRTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasReadRTrace s before front ∧ before.pc = s.pc + 0x6c#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ [instructionObservation zeroR before] ∧
    t = execute zeroR before

theorem Entry.replay_zero_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (r : inputR s = 0) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120028 ∧
      t.pc = s.pc + 0x2f8#64 ∧ t.sp = s.sp - 928#64 ∧ t.status = .Running ∧
      t.readReg64 .x22 = s.readReg64 .x3 ∧ t.readReg64 .x23 = 0#64 ∧
      (∀ p, ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p →
        t.mem.cells p = (frameMem s 96#64).cells p) ∧ hasZeroRTrace s t events := by
  obtain ⟨events, mid, run', bound, pc, stack, live, pointers, result, cells, limbs, tested, _, traced⟩ := h.read_r key
  have step := zeroR_replay pc (run'.keeps_code (h.code .verify)) live
  have zero : mid.readReg64 .x13 = 0#64 := by
    rw [tested]
    apply (anyLimb_zero _).mpr
    exact zero_value _ (by rw [limbs, inputR_words, r])
  have stepped : execute zeroR mid = mid.setPC (s.pc + 0x2f8#64) := by
    rw [zero_r_step, if_pos zero, pc, BitVec.add_assoc]
    rfl
  have cost : (events ++ [instructionObservation zeroR mid]).length ≤ 120028 := by
    rw [List.length_append]
    change events.length + 1 ≤ 120028
    omega
  rw [stepped] at step
  exact ⟨_, _, run'.append step, cost, rfl, stack, live,
    pointers.output, result, fun p hp => by
      change mid.mem.cells p = _
      exact cells p hp, ⟨mid, events, traced, pc, stack, live, rfl, stepped.symm⟩⟩

theorem Entry.reject_zero_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (r : inputR s = 0) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120038 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∃ before front tail, hasZeroRTrace s before front ∧ before.pc = s.pc + 0x2f8#64 ∧
        before.sp = s.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = s.readReg64 .x3 ∧
        PublishedTrace before out tail ∧ events = front ++ tail) := by
  obtain ⟨events, before, run, cost, pc, sp, live, dest, flag, cells, traced⟩ := h.replay_zero_r key r
  obtain ⟨tail, out, execution, tailLength, returned, running, stack, status, result, saved, frame, published⟩ :=
    h.publishReturn run pc sp live dest (fun p hp => cells p (h.liftAvoidsSaved p hp))
      (fun p hp _ => h.afterLiftCells cells p hp)
  exact ⟨events ++ tail, out, execution, by rw [List.length_append, tailLength]; omega,
    returned, running, stack, status, result.trans flag, saved, frame,
    ⟨before, events, tail, traced, pc, sp, live, dest, published, rfl⟩⟩

end Discv5.Imported.Secp256k1Verify.ARM64
