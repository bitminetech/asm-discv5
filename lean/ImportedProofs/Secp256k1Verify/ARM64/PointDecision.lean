import ImportedProofs.Secp256k1Verify.ARM64.PrepareHash

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.P256.PointLoad.ARM64 (modulusLimbs)
open Secp256k1LiftX.ARM64 (difference)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def affineX : List Instr :=
  [address .x15 .sp 480,
    .ldp .W64 false .x9 .x10 (.Offset .x15 0), .ldp .W64 false .x11 .x12 (.Offset .x15 16)]

private def xor (d a b : Reg) : Instr := .logicalShift .W64 .EOR d a b .LSL 0
private def or (d a b : Reg) : Instr := .logicalShift .W64 .ORR d a b .LSL 0

def comparePoint : List Instr :=
  [address .x15 .sp 544,
    .ldp .W64 false .x13 .x14 (.Offset .x15 0), .ldp .W64 false .x15 .x16 (.Offset .x15 16),
    xor .x9 .x9 .x13, xor .x10 .x10 .x14, xor .x11 .x11 .x15, xor .x12 .x12 .x16,
    or .x9 .x9 .x10, or .x11 .x11 .x12, or .x9 .x9 .x11,
    .addSubImm .W64 .SUBS .xzr .x9 0 false, .condSelect .W64 .CSINC .x23 .xzr .xzr .NE]

theorem affine_x_checked : checkStraightLine image 0x294 affineX = true := by decide +kernel
theorem compare_point_checked : checkStraightLine image 0x2c8 comparePoint = true := by decide +kernel

structure LoadedAffine (s t : State) : Prop where
  value : loadedLimbs t = readLimbs s.mem (s.sp + 480#64)
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem affine_x (s : State) (grant : ReadBlock s.mem (s.sp + 480#64)) :
    LoadedAffine s (runDecoded affineX s) := by
  obtain ⟨a, b, c, d⟩ := grant
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c d
  constructor <;> simp (config := {decide := true}) [affineX, address, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Reg.x15, loadedLimbs, readLimbs, BitVec.add_assoc, a, b, c, d]

structure ComparedPoint (s t : State) : Prop where
  verdict : t.readReg64 .x23 = if difference (loadedLimbs s) (readLimbs s.mem (s.sp + 544#64)) = 0#64 then 1#64 else 0#64
  pc : t.pc = s.pc + 48#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = s.status

private def compareDifference : List Instr := comparePoint.take 10
private def flagEquality : List Instr := comparePoint.drop 10

private theorem compare_parts : comparePoint = compareDifference ++ flagEquality := rfl

private structure Differed (s t : State) : Prop where
  difference : t.readReg64 .x9 = difference (loadedLimbs s) (readLimbs s.mem (s.sp + 544#64))
  pc : t.pc = s.pc + 40#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  outPtr : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
private theorem limb_difference (s : State) (grant : ReadBlock s.mem (s.sp + 544#64)) :
    Differed s (runDecoded compareDifference s) := by
  obtain ⟨a, b, c, d⟩ := grant
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c d
  constructor <;> simp (config := {decide := true}) [compareDifference, comparePoint, address, xor, or,
    runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16, loadedLimbs, readLimbs, difference,
    BitVec.add_assoc, a, b, c, d]

open Arm64 in
set_option linter.unusedSimpArgs false in
private theorem set_equality (s : State) :
    let t := runDecoded flagEquality s
    t.readReg64 .x23 = (if s.readReg64 .x9 = 0#64 then 1#64 else 0#64) ∧
    t.pc = s.pc + 8#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.status = s.status := by
  simp (config := {decide := true}) [flagEquality, comparePoint, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, execCondSelect, ConditionHolds,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPState, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x22, Reg.x23, BitVec.add_assoc]
  have z (a : BitVec 64) : (AddWithCarry64 a (0xffffffffffffffff#64) true).2.z = (a == 0#64) := by
    unfold AddWithCarry64
    bv_decide
  rw [z]
  split <;> simp_all

theorem compare_point (s : State) (grant : ReadBlock s.mem (s.sp + 544#64)) :
    ComparedPoint s (runDecoded comparePoint s) := by
  rw [compare_parts, Crypto.Poly1305.ARM64.run_append]
  let u := runDecoded compareDifference s
  have found : Differed s u := limb_difference s grant
  obtain ⟨flag, pc, mem, stack, out, live⟩ := set_equality u
  refine ⟨?_, ?_, mem.trans found.memory, stack.trans found.stack, out.trans found.outPtr, live.trans found.live⟩
  · rw [flag, found.difference]
  · rw [pc, found.pc, BitVec.add_assoc]
    rfl


private theorem words_injective (left right : Words) (eq : left.value = right.value) : left = right := by
  have v (w : Words) :
      w.value = w.low.toNat + 18446744073709551616 * w.midLow.toNat +
        340282366920938463463374607431768211456 * w.midHigh.toNat +
        6277101735386680763835789423207666416102355444464034512896 * w.high.toNat := by
    simp only [Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
  rw [v, v] at eq
  cases left
  cases right
  simp only [Words.mk.injEq] at *
  repeat' apply And.intro
  all_goals apply BitVec.eq_of_toNat_eq; omega

def DecisionTrace (s out : State) (events : List InstructionObservation) : Prop :=
  ∃ a b, a = runDecoded affineX s ∧ b = runDecoded reduceOrder a ∧
    out = runDecoded comparePoint b ∧
    events = Crypto.HMACSHA256.ARM64.decodedEvents affineX s ++
      Crypto.HMACSHA256.ARM64.decodedEvents reduceOrder a ++ Crypto.HMACSHA256.ARM64.decodedEvents comparePoint b ∧
    a.readReg64 .x26 = s.readReg64 .x26 ∧ b.pc = s.pc + 52#64 ∧ b.sp = s.sp ∧
    a.status = .Running ∧ b.status = .Running

theorem Entry.pointDecision {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (pc : t.pc = s.pc + 0x294#64)
    (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (dest : t.readReg64 .x22 = s.readReg64 .x3)
    (table : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset) (frame : BodyFrame s t) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 25 ∧
      out.pc = s.pc + 0x2f8#64 ∧ out.sp = s.sp - 928#64 ∧ out.status = .Running ∧
      out.readReg64 .x22 = s.readReg64 .x3 ∧ BodyFrame s out ∧
      (out.readReg64 .x23 = if (readLimbs t.mem (t.sp + 480#64)).value % order =
        (readLimbs t.mem (t.sp + 544#64)).value then 1#64 else 0#64) ∧ DecisionTrace t out tail := by
  let a := runDecoded affineX t
  have load : LoadedAffine t a := affine_x t (h.localRead run sp 480 (by decide))
  have loadRun := fragment affine_x_checked pc (run.keeps_code (h.code .verify)) (load.live.trans live)
  have pcA : a.pc = s.pc + 0x2a0#64 := by rw [load.pc, pc, BitVec.add_assoc]; rfl
  have linkedFrame : BodyFrame s a := frame.transfer (fun p _ => by rw [load.memory])
  have field : FourWords a (a.readReg64 .x26) := by
    rw [load.orderPtr, table]
    exact four_words (readable_on h.imageGrant (h.linkedCells linkedFrame)) orderRecordOffset
      (by decide : orderRecordOffset + 32 ≤ 0x1418)
  have modulus : (readLimbs a.mem (a.readReg64 .x26)).value = order := by
    rw [load.orderPtr, table]
    exact h.orderAt linkedFrame
  let b := runDecoded reduceOrder a
  have reduced : Reduced a b := reduce_order a field modulus
  have runA := run.append loadRun
  have reduceRun := fragment point_reduce_checked pcA (runA.keeps_code (h.code .verify))
    (reduced.live.trans (load.live.trans live))
  have runB := runA.append reduceRun
  have pcB : b.pc = s.pc + 0x2c8#64 := by rw [reduced.pc, pcA, BitVec.add_assoc]; rfl
  have spB := reduced.stack.trans (load.stack.trans sp)
  let out := runDecoded comparePoint b
  have compared : ComparedPoint b out := compare_point b (h.localRead runB spB 544 (by decide))
  have running := compared.live.trans (reduced.live.trans (load.live.trans live))
  have compareRun := fragment compare_point_checked pcB (runB.keeps_code (h.code .verify)) running
  let tail := Crypto.HMACSHA256.ARM64.decodedEvents affineX t ++
    Crypto.HMACSHA256.ARM64.decodedEvents reduceOrder a ++ Crypto.HMACSHA256.ARM64.decodedEvents comparePoint b
  refine ⟨tail, out, ?_, ?_, ?_, compared.stack.trans spB, running,
    compared.outPtr.trans (reduced.output.trans (load.outPtr.trans dest)),
    frame.transfer (fun p _ => by rw [compared.memory, reduced.memory, load.memory]), ?_,
    ⟨a, b, rfl, rfl, rfl, rfl, load.orderPtr, ?_, reduced.stack.trans load.stack,
      load.live.trans live, reduced.live.trans (load.live.trans live)⟩⟩
  · simpa only [tail, List.append_assoc] using runB.append compareRun
  · dsimp only [tail]
    rw [List.length_append, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  · rw [compared.pc, pcB, BitVec.add_assoc]
    rfl
  · have equal : difference (loadedLimbs b) (readLimbs b.mem (b.sp + 544#64)) = 0#64 ↔
        (loadedLimbs b).value = (readLimbs b.mem (b.sp + 544#64)).value :=
      (Secp256k1LiftX.ARM64.difference_zero _ _).trans ⟨congrArg Words.value, words_injective _ _⟩
    rw [compared.verdict, if_congr equal rfl rfl,
      reduced.value, load.value, reduced.memory, load.memory, reduced.stack, load.stack]
  · rw [reduced.pc, load.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.ARM64
