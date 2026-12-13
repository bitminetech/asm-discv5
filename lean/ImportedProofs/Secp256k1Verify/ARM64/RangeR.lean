import ImportedProofs.Secp256k1Verify.ARM64.ZeroR
import ImportedProofs.Secp256k1Verify.ARM64.SignatureCompare

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1LiftX.ARM64 (wrapperScope)

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

theorem range_r_step (s : State) :
    execute rangeR s = if s.pstate.c = true then s.setPC (s.pc + 0x270#64) else s.advancePC := rfl

theorem rangeR_pure : PureOperation rangeR where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [range_r_step]; split <;> rfl
  projects := by
    intro s
    rw [range_r_step, range_r_step, projection_pc]
    change CPUProjection (if s.pstate.c = true then s.setPC (s.pc + _) else s.advancePC) =
      if s.pstate.c = true then (CPUProjection s).setPC (s.pc + _) else (CPUProjection s).advancePC
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [range_r_step]; split <;> rfl

theorem rangeR_replay {base : Word} {s : State}
    (pc : s.pc = base + 0x88#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation rangeR s] (execute rangeR s) := by
  apply one_step (.pure rangeR_pure) rangeR_checked (by decide) pc loaded live
  rw [range_r_step]
  split <;> exact live

structure RScan (s t : State) (point : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0x88#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  pointers : WrapperPointers s t
  result : t.readReg64 .x23 = 0#64
  frame : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p → t.mem.cells p = (frameMem s 96#64).cells p
  limbs : loadedLimbs t = digestWords s.mem (s.readReg64 .x2)
  key : returnedPoint (liftState s) t = montgomeryPoint point
  accepted : t.pstate.c = false ↔ inputR s < order

def hasCompareRTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasZeroRTrace s before front ∧ before.pc = s.pc + 0x70#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    before.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset ∧
    trace = front ++ decodedEvents compareR before ∧ t = runDecoded compareR before

theorem Entry.compare_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (nonzeroR : inputR s ≠ 0) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120034 ∧ RScan s t point ∧ hasCompareRTrace s t events := by
  obtain ⟨events, t, run, cost, pc, sp, live, pointers, flag, cells, limbs, tested, pointValue, traced⟩ := h.read_r key
  have nonzero : t.readReg64 .x13 ≠ 0#64 := by
    rw [tested]
    intro zero
    have value := congrArg Crypto.P256.ModAdd.Words.value ((anyLimb_zero _).mp zero)
    rw [limbs, inputR_words] at value
    have eq : inputR s = 0 := value
    exact nonzeroR eq
  let prep := t.advancePC
  have next : execute zeroR t = prep := by rw [zero_r_step, if_neg nonzero]
  have branch := zeroR_replay pc (run.keeps_code (h.code .verify)) live
  rw [next] at branch
  have front := run.append branch
  have prepPC : prep.pc = s.pc + 0x70#64 := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have same p (inside : (linked s).Contains p) : prep.mem.cells p = s.mem.cells p :=
    h.afterLiftCells cells p (fun privateByte => h.stackCode p ⟨privateByte, inside⟩)
  have access := four_words (readable_on h.imageGrant same) orderRecordOffset
    (by decide : orderRecordOffset + 32 ≤ 0x1418)
  have allowed : FourWords prep (prep.readReg64 .x26) := by
    change FourWords prep (t.readReg64 .x26)
    rw [pointers.order]
    exact access
  let checked := runDecoded compareR prep
  have compare : ComparedR prep checked := compare_r_effect prep allowed
  have phase := fragment compareR_checked prepPC (front.keeps_code (h.code .verify)) (compare.live.trans live)
  have checkedPC : checked.pc = s.pc + 0x88#64 := by
    rw [compare.pc, prepPC, BitVec.add_assoc]
    rfl
  have full := front.append phase
  have constants := read_limbs_on h.imageGrant.valid same orderRecordOffset
    (by decide : orderRecordOffset + 32 ≤ 0x1418)
  have bound : (readLimbs prep.mem (prep.readReg64 .x26)).value = order := by
    change (readLimbs prep.mem (t.readReg64 .x26)).value = order
    rw [pointers.order]
    refine (congrArg _ constants).trans h.orderValue
  have value : (loadedLimbs prep).value = inputR s := by
    change (loadedLimbs t).value = _
    rw [limbs, inputR_words]
  refine ⟨_, checked, full, ?_, ⟨checkedPC, compare.stack.trans sp, compare.live.trans live,
    ⟨compare.hash.trans pointers.hash, compare.signature.trans pointers.signature,
      compare.output.trans pointers.output, compare.order.trans pointers.order⟩,
    compare.result.trans flag, fun p hp => ?_, compare.scalar.trans limbs, ?_, ?_⟩,
    ⟨prep, _, ⟨t, events, traced, pc, sp, live, rfl, next.symm⟩, prepPC, sp, live, pointers.order, rfl, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length]
    change events.length + 1 + 6 ≤ 120034
    omega
  · rw [compare.memory]
    exact cells p hp
  · unfold returnedPoint Secp256k1LiftX.ARM64.LimbSlot.contents
    rw [compare.memory]
    exact pointValue
  · rw [compare.accept, value, bound]

def hasRangeRTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasCompareRTrace s before front ∧ before.pc = s.pc + 0x88#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ [instructionObservation rangeR before] ∧ t = execute rangeR before

theorem Entry.replay_range_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (r : order ≤ inputR s) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120035 ∧
      t.pc = s.pc + 0x2f8#64 ∧ t.sp = s.sp - 928#64 ∧ t.status = .Running ∧
      t.readReg64 .x22 = s.readReg64 .x3 ∧ t.readReg64 .x23 = 0#64 ∧
      (∀ p, ¬ (wrapperScope (liftState s)).exclusive p → t.mem.cells p = (frameMem s 96#64).cells p) ∧ hasRangeRTrace s t events := by
  have nz : inputR s ≠ 0 := by have := order_positive; omega
  obtain ⟨events, checked, run, bound, scan, traced⟩ := h.compare_r key nz
  have gate := rangeR_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  have carry : checked.pstate.c = true := by
    cases c : checked.pstate.c with
    | false => exact False.elim (Nat.not_lt_of_ge r (scan.accepted.mp c))
    | true => rfl
  have taken : execute rangeR checked = checked.setPC (s.pc + 0x2f8#64) := by
    rw [range_r_step, if_pos carry, scan.pc, BitVec.add_assoc]
    rfl
  rw [taken] at gate
  refine ⟨_, _, run.append gate, ?_, rfl, scan.stack, scan.live,
    scan.pointers.output, scan.result, scan.frame,
    ⟨checked, events, traced, scan.pc, scan.stack, scan.live, rfl, taken.symm⟩⟩
  rw [List.length_append]
  change events.length + 1 ≤ 120035
  omega

theorem Entry.accept_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (positive : 0 < inputR s) (bound : inputR s < order) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120035 ∧
      t.pc = s.pc + 0x8c#64 ∧ t.sp = s.sp - 928#64 ∧ t.status = .Running ∧
      WrapperPointers s t ∧ t.readReg64 .x23 = 0#64 ∧
      (∀ p, ¬ (wrapperScope (liftState s)).exclusive p → t.mem.cells p = (frameMem s 96#64).cells p) ∧
      loadedLimbs t = digestWords s.mem (s.readReg64 .x2) ∧
      returnedPoint (liftState s) t = montgomeryPoint point ∧ hasRangeRTrace s t events := by
  obtain ⟨events, checked, run, cost, scan, traced⟩ := h.compare_r key (Nat.ne_of_gt positive)
  have gate := rangeR_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  have notTaken : execute rangeR checked = checked.advancePC := by
    rw [range_r_step, (scan.accepted.mpr bound)]
    rfl
  rw [notTaken] at gate
  have pc : checked.advancePC.pc = s.pc + 0x8c#64 := by
    change checked.pc + 4#64 = _
    rw [scan.pc, BitVec.add_assoc]
    rfl
  have pointers : WrapperPointers s checked.advancePC :=
    ⟨scan.pointers.hash, scan.pointers.signature, scan.pointers.output, scan.pointers.order⟩
  refine ⟨_, _, run.append gate, ?_, pc, scan.stack, scan.live, pointers, scan.result,
    scan.frame, scan.limbs, scan.key,
    ⟨checked, events, traced, scan.pc, scan.stack, scan.live, rfl, notTaken.symm⟩⟩
  rw [List.length_append]
  change events.length + 1 ≤ 120035
  omega

theorem Entry.reject_range_r {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (r : order ≤ inputR s) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120045 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∃ before front tail, hasRangeRTrace s before front ∧ before.pc = s.pc + 0x2f8#64 ∧
        before.sp = s.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = s.readReg64 .x3 ∧
        PublishedTrace before out tail ∧ events = front ++ tail) := by
  obtain ⟨events, before, run, cost, pc, sp, live, dest, flag, cells, traced⟩ := h.replay_range_r key r
  obtain ⟨tail, out, execution, tailLength, returned, running, stack, status, result, saved, frame, published⟩ :=
    h.publishReturn run pc sp live dest (fun p hp => cells p (h.liftAvoidsSaved p hp))
      (fun p hp _ => h.afterLiftCells cells p hp)
  exact ⟨events ++ tail, out, execution, by rw [List.length_append, tailLength]; omega,
    returned, running, stack, status, result.trans flag, saved, frame,
    ⟨before, events, tail, traced, pc, sp, live, dest, published, rfl⟩⟩

end Discv5.Imported.Secp256k1Verify.ARM64
