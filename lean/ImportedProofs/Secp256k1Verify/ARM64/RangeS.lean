import ImportedProofs.Secp256k1Verify.ARM64.SignaturePath

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length savedRegister)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.PointLoad.ARM64 (modulusLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1LiftX (ProjectivePoint liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure ComparedS (s t : State) : Prop where
  reject : t.pstate.c = false ↔
    (readLimbs s.mem (s.pc + 0x1334#64)).value < (loadedLimbs s).value
  scalar : loadedLimbs t = loadedLimbs s
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  order : t.readReg64 .x26 = s.readReg64 .x26
  pc : t.pc = s.pc + 28#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

private def pointBound (s : State) := (s.writeReg64 .x17 (s.pc + 0x1334#64)).advancePC

private theorem point_bound_step (s : State) :
    runDecoded [.adr false .x17 0x1334] s = pointBound s := rfl

theorem compare_s_effect (s : State) (access : FourWords s (s.pc + 0x1334#64)) :
    ComparedS s (runDecoded compareS s) := by
  let u := pointBound s
  have pointer : u.readReg64 .x17 = s.pc + 0x1334#64 := rfl
  have read : FourWords u (u.readReg64 .x17) := by
    rw [pointer]
    exact ⟨access.w0, access.w1, access.w2, access.w3⟩
  let v := runDecoded (loadBound .x17) u
  have bound : BoundLoaded u v .x17 := bound_loaded u _ (.inr rfl) read
  have result := compare_low_s_effect v
  rw [show compareS = ([.adr false .x17 0x1334] ++ loadBound .x17) ++ compareLowS from rfl,
    run_append, run_append, point_bound_step]
  change ComparedS s (runDecoded compareLowS v)
  have reg (r : BitVec 5) :
      (runDecoded compareLowS v).readReg64 (.gpr r) = v.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, result.registers]
  have a : (runDecoded compareLowS v).readReg64 .x9 = v.readReg64 .x9 := reg 9
  have b : (runDecoded compareLowS v).readReg64 .x10 = v.readReg64 .x10 := reg 10
  have c : (runDecoded compareLowS v).readReg64 .x11 = v.readReg64 .x11 := reg 11
  have d : (runDecoded compareLowS v).readReg64 .x12 = v.readReg64 .x12 := reg 12
  refine ⟨?_, ?_, (reg 23).trans bound.result, (reg 22).trans bound.output,
    (reg 21).trans bound.signature, (reg 20).trans bound.hash, (reg 26).trans bound.order,
    ?_, result.memory.trans bound.memory, result.stack.trans bound.stack, result.live.trans bound.live⟩
  · rw [compare_low_s_reject, bound.words, bound.scalar, pointer]
    rfl
  · unfold loadedLimbs
    rw [a, b, c, d]
    exact bound.scalar
  · rw [result.pc, bound.pc]
    change s.pc + 4#64 + 8#64 + 16#64 = _
    simp only [BitVec.add_assoc]
    rfl

theorem range_s_step (s : State) :
    execute rangeS s = if s.pstate.c = false then s.setPC (s.pc + 0x218#64) else s.advancePC := by
  change (if !s.pstate.c then s.setPC (s.pc + 0x218#64) else s.advancePC) = _
  cases s.pstate.c <;> simp

theorem rangeS_pure : PureOperation rangeS where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [range_s_step]; split <;> rfl
  projects := by
    intro s
    rw [range_s_step, range_s_step, projection_pc]
    change CPUProjection (if s.pstate.c = false then s.setPC (s.pc + _) else s.advancePC) =
      if s.pstate.c = false then (CPUProjection s).setPC (s.pc + _) else (CPUProjection s).advancePC
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [range_s_step]; split <;> rfl

theorem rangeS_replay {base : Word} {s : State}
    (pc : s.pc = base + 0xe0#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation rangeS s] (execute rangeS s) := by
  apply one_step (.pure rangeS_pure) rangeS_checked (by decide) pc loaded live
  rw [range_s_step]
  split <;> exact live

structure SRange (s t : State) (point : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0xe0#64
  stack : t.sp = s.sp - 928#64
  live : t.status = .Running
  pointers : WrapperPointers s t
  result : t.readReg64 .x23 = 0#64
  limbs : loadedLimbs t = digestWords s.mem (s.readReg64 .x2 + 32#64)
  savedR : (readLimbs t.mem (t.sp + 544#64)).value = inputR s
  key : returnedPoint (liftState s) t = montgomeryPoint point
  frame : BodyFrame s t
  reject : t.pstate.c = false ↔ halfOrder < inputS s

def hasCompareSTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasZeroSTrace s before front ∧ before.pc = s.pc + 0xc4#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ decodedEvents compareS before ∧ t = runDecoded compareS before

theorem Entry.compare_s {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (positive : 0 < inputR s) (range : inputR s < order)
    (nonzeroS : inputS s ≠ 0) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧ events.length ≤ 120056 ∧ SRange s t point ∧ hasCompareSTrace s t events := by
  obtain ⟨events, t, run, cost, scan, traced⟩ := h.read_s key positive range
  have gate := zeroS_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  let u := t.advancePC
  have began : execute zeroS t = u := by rw [zero_s_step, if_neg (fun z => nonzeroS (scan.zero_test.mp z))]
  rw [began] at gate
  have start := run.append gate
  have upc : u.pc = s.pc + 0xc4#64 := by
    change t.pc + 4#64 = _
    rw [scan.pc, BitVec.add_assoc]
    rfl
  have ptr : u.pc + 0x1334#64 = s.pc + BitVec.ofNat 64 halfOrderOffset := by
    rw [upc, BitVec.add_assoc]
    rfl
  have same p (hp : (linked s).Contains p) : u.mem.cells p = s.mem.cells p :=
    scan.frame.external p (fun hs => h.stackCode p ⟨hs, hp⟩)
  have access : FourWords u (u.pc + 0x1334#64) := by
    rw [ptr]
    exact four_words (readable_on h.imageGrant same) halfOrderOffset (by decide : halfOrderOffset + 32 ≤ 0x1418)
  let v := runDecoded compareS u
  have effect : ComparedS u v := compare_s_effect u access
  have replay := fragment compareS_checked upc (start.keeps_code (h.code .verify)) (effect.live.trans scan.live)
  have bound : (readLimbs u.mem (u.pc + 0x1334#64)).value = halfOrder := by
    rw [ptr]
    exact (congrArg Crypto.P256.ModAdd.Words.value
      (read_limbs_on h.imageGrant.valid same halfOrderOffset (by decide : halfOrderOffset + 32 ≤ 0x1418))).trans h.lowS
  have scalar : (loadedLimbs u).value = inputS s := by
    change (loadedLimbs t).value = _
    rw [scan.limbs, inputS_words]
  have readR : (readLimbs v.mem (v.sp + 544#64)).value = inputR s := by
    rw [effect.memory, effect.stack]
    exact scan.savedR
  have pointValue : returnedPoint (liftState s) v = montgomeryPoint point := by
    unfold returnedPoint Secp256k1LiftX.ARM64.LimbSlot.contents
    rw [effect.memory]
    exact scan.key
  have frame : BodyFrame s v := scan.frame.transfer (fun p _ => by rw [effect.memory]; rfl)
  refine ⟨_, v, start.append replay, ?_, ⟨?_, effect.stack.trans scan.stack, effect.live.trans scan.live,
    ⟨effect.hash.trans scan.pointers.hash, effect.signature.trans scan.pointers.signature,
      effect.output.trans scan.pointers.output, effect.order.trans scan.pointers.order⟩,
    effect.result.trans scan.result, effect.scalar.trans scan.limbs, readR, pointValue, frame, ?_⟩, ⟨u, _,
      ⟨t, events, traced, scan.pc, scan.stack, scan.live, rfl, began.symm⟩,
      upc, scan.stack, scan.live, rfl, rfl⟩⟩
  · rw [List.length_append, List.length_append, decodedEvents_length]
    change events.length + 1 + 7 ≤ 120056
    omega
  · rw [effect.pc, upc, BitVec.add_assoc]
    rfl
  · rw [effect.reject, bound, scalar]

def hasRangeSTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before front, hasCompareSTrace s before front ∧ before.pc = s.pc + 0xe0#64 ∧
    before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    trace = front ++ [instructionObservation rangeS before] ∧ t = execute rangeS before

theorem Entry.reject_range_s {s : State} {point : ProjectivePoint} (h : Entry s)
    (key : liftX (inputTag s) (inputX s) = some point) (positive : 0 < inputR s) (range : inputR s < order)
    (badS : halfOrder < inputS s) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 120067 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∃ before front tail, hasRangeSTrace s before front ∧ before.pc = s.pc + 0x2f8#64 ∧
        before.sp = s.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = s.readReg64 .x3 ∧
        PublishedTrace before out tail ∧ events = front ++ tail) := by
  obtain ⟨events, t, run, cost, scan, traced⟩ := h.compare_s key positive range (by omega)
  have gate := rangeS_replay scan.pc (run.keeps_code (h.code .verify)) scan.live
  have taken : execute rangeS t = t.setPC (s.pc + 0x2f8#64) := by
    rw [range_s_step, if_pos (scan.reject.mpr badS), scan.pc, BitVec.add_assoc]
    rfl
  rw [taken] at gate
  obtain ⟨tail, out, execution, tailLength, returned, running, stack, status, result, saved, frame, published⟩ :=
    h.publishReturn (run.append gate) rfl scan.stack scan.live scan.pointers.output scan.frame.saved
      (fun p hp _ => scan.frame.external p hp)
  refine ⟨_, out, execution, ?_, returned, running, stack, status, result.trans scan.result, saved, frame,
    ⟨t.setPC (s.pc + 0x2f8#64), events ++ [instructionObservation rangeS t], tail,
      ⟨t, events, traced, scan.pc, scan.stack, scan.live, rfl, taken.symm⟩,
      rfl, scan.stack, scan.live, scan.pointers.output, published, rfl⟩⟩
  rw [List.length_append, List.length_append, tailLength]
  change events.length + 1 + 10 ≤ 120067
  omega

end Discv5.Imported.Secp256k1Verify.ARM64
