import Models.Discv5PrefixEqualARM64
import Reference.Discv5PrefixEqual

namespace Discv5.Model.PrefixEqual.ARM64

open Arm64

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (index : Nat) (bound : index < Image.arm64Words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index)) =
      some instructions[index]! := by
  obtain ⟨aligned, executable, contents⟩ := loaded index bound
  have instructionBound : index < instructions.length := bound
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[index]?) decode_image
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem instructionBound, Option.map_some] at decoded
  have codeWord : decode Image.arm64Words[index]! = some instructions[index]! := by
    simpa [getElem!_pos, bound, instructionBound] using Option.some.inj decoded
  have noHook : (program base).externAt? (base + BitVec.ofNat 64 (4 * index)) = none := rfl
  simp only [Program.fetchMem, noHook, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, executable, Bool.not_true, contents, codeWord]

theorem setup_effect (s : State) :
    execute [setup] s = (s.writeReg64 (.gpr 6) 0).advancePC := by
  simp [execute, setup, execInstWithSvc, evalLogical, shiftVal, shift32,
    State.readReg, State.writeReg, State.readReg32, State.readReg64]

private theorem compare_eight (x : BitVec 64) :
    ((AddWithCarry64 x 0xfffffffffffffff7#64 true).2.c = false) ↔ x.ult 8#64 = true := by
  let sum := 1#65 + (0xfffffffffffffff7#65 + x.setWidth 65)
  have bound := x.isLt
  have sumNat : sum.toNat = 2^64 - 8 + x.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = false ↔ x.ult 8#64 = true
  rw [BitVec.msb_eq_decide, sumNat]
  simp [BitVec.ult]
  omega

def checked (s : State) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 2)) (~~~8#64) true).2).advancePC

theorem guard_effect (s : State) :
    execute guard s =
      if (s.readReg64 (.gpr 2)).ult 8#64
      then (checked s).setPC (s.pc + 32#64)
      else (checked s).advancePC := by
  simp [guard, execute, checked, execInstWithSvc, evalAddSub, ConditionHolds,
    State.writeReg, State.writeReg64, State.setPC, State.advancePC, State.setPState,
    State.readReg64, compare_eight, BitVec.add_assoc]
  rfl

theorem remainder_guard_effect (s : State) :
    execute [remainderGuard] s =
      if s.readReg64 (.gpr 2) = 0 then s.setPC (s.pc + 32) else s.advancePC := by
  simp [execute, remainderGuard, execInstWithSvc, State.readReg]

private theorem subtract (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, ite_true, BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)]
  simp only [BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  change 1#64 + (~~~y + x) = x + (~~~y + 1#64)
  ac_rfl

theorem body_effect (s : State)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    let left := s.regs.read 0
    let right := s.regs.read 1
    let byteB := s.mem.read8 right
    let xor := ((s.mem.read8 left) ^^^ byteB).zeroExtend 64
    let regs := (s.regs.write 0 (left + 1)).write 3 ((s.mem.read8 left).zeroExtend 64)
      |>.write 1 (right + 1)
      |>.write 4 (byteB.zeroExtend 64)
      |>.write 3 xor
      |>.write 6 (((s.regs.read 6).truncate 32 ||| xor.truncate 32).zeroExtend 64)
      |>.write 2 (s.regs.read 2 - 8)
    execute body s = { s with regs, pc := s.pc - 8#64 } := by
  simp only [RegFile.read] at readA readB
  have decrement : (AddWithCarry64 (s.regs.regs 2#5) 0xfffffffffffffff7#64 true).1 =
      s.regs.regs 2#5 - 8#64 := subtract (s.regs.regs 2#5) 8#64
  simp [body, execute, leftLoad, rightLoad, difference, accumulate, execInstWithSvc,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, RegFile.write, RegFile.read, evalLogical, evalAddSub,
    decrement, shiftVal, shift32, MemWidth.bytes, Memory.readSized, readA, readB,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem shift_xor_eq_zero (a b : BitVec 8) (k : Nat) :
    (a ^^^ b).setWidth 32 >>> k = 0#32 ↔ a >>> k = b >>> k := by
  rw [BitVec.setWidth_xor, BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff]
  rw [← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 32),
    ← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 32)]
  constructor
  · intro h
    have projected := congrArg (BitVec.setWidth 8) h
    change ((a >>> k).setWidth 32).setWidth 8 = ((b >>> k).setWidth 32).setWidth 8 at projected
    rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)] at projected
    exact projected
  · exact congrArg (BitVec.setWidth 32)

private theorem zero_compare (x : BitVec 32) :
    (AddWithCarry32 x 0xffffffff#32 true).2.z = (x == 0#32) := by
  have unchanged : (1#33 + (0xffffffff#33 + x.setWidth 33)).setWidth 32 = x := by
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq, ← BitVec.add_assoc]
    change 0#32 + x = x
    exact BitVec.zero_add x
  change ((1#33 + (0xffffffff#33 + x.setWidth 33)).setWidth 32 == 0#32) = _
  rw [unchanged]

theorem finish_effect (s : State) :
    let final := execute finish s
    final.regs.read 0#5 = (if (s.regs.read 6#5).truncate 32 = 0 then 1 else 0) ∧
      final.pc = s.regs.read 30#5 ∧ final.mem = s.mem ∧ final.sp = s.sp ∧
      final.status = s.status := by
  simp [finish, execute, execInstWithSvc, State.readReg, State.readReg64,
    State.readReg32, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
    State.setPState, RegFile.write, RegFile.read, evalAddSub, ConditionHolds, zero_compare]

theorem remainder_effect (s : State)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    let a := s.mem.read8 (s.regs.read 0#5)
    let b := s.mem.read8 (s.regs.read 1#5)
    let xor := (a ^^^ b).zeroExtend 64
    let shift := 8#64 - s.regs.read 2#5
    let residual := (xor.truncate 32 >>> ((shift.truncate 32).toNat % 32)).zeroExtend 64
    let regs := (s.regs.write 3 (a.zeroExtend 64)).write 4 (b.zeroExtend 64)
      |>.write 3 xor |>.write 5 8 |>.write 5 shift |>.write 3 residual
      |>.write 6 (((s.regs.read 6).truncate 32 ||| residual.truncate 32).zeroExtend 64)
    execute remainderBody s = { s with regs, pc := s.pc + 28#64 } := by
  simp only [RegFile.read] at readA readB
  have shrink : (AddWithCarry64 8#64 (~~~s.regs.regs 2#5) true).1 =
      8#64 - s.regs.regs 2#5 := subtract _ _
  simp [remainderBody, execute, leftLoad, rightLoad, difference, accumulate, execInstWithSvc,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg, State.readReg64, State.readReg32, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, RegFile.write, RegFile.read, evalLogical, evalAddSub,
    shrink, shiftVal, shift32, shift64, MemWidth.bytes, Memory.readSized, readA, readB,
    BitVec.add_assoc]
  simp only [← BitVec.setWidth_xor,
    ← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 32)),
    BitVec.setWidth_setWidth (by decide : ¬ (32 < 8 ∧ 32 < 64))]

end Discv5.Model.PrefixEqual.ARM64
