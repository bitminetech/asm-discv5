import Models.Discv5CopyARM64

namespace Discv5.Copy.ARM64

open Arm64

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem image_fetch {base : Addr} {memory : Arm64.Memory} (loaded : ImageLoaded base memory) (i : Fin 12) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) = some instructions[i.val]! := by
  have decoding : ∀ j : Fin 12, decode words[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoding i

private theorem carry_for_eight (n : Addr) :
    (AddWithCarry64 n (~~~(8 : Addr)) true).2.c = decide (8 ≤ n) := by
  change (1#65 + ((~~~(8 : Addr)).zeroExtend 65 + n.zeroExtend 65)).msb = decide (8 ≤ n)
  rw [BitVec.msb_eq_decide]
  change decide (2 ^ 64 ≤ (1#65 + ((~~~(8 : Addr)).zeroExtend 65 + n.zeroExtend 65)).toNat) =
    decide (8 ≤ n.toNat)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
  change decide (2 ^ 64 ≤ (1 + ((2 ^ 64 - 9) + n.toNat) % 2 ^ 65) % 2 ^ 65) =
    decide (8 ≤ n.toNat)
  have limit := n.isLt
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 9 + n.toNat < 2 ^ 65)]
  rw [Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 9 + n.toNat) < 2 ^ 65)]
  by_cases small : 8 ≤ n.toNat
  · simp [small, show 2 ^ 64 ≤ 1 + (2 ^ 64 - 9 + n.toNat) by omega]
  · simp [small, show ¬ 2 ^ 64 ≤ 1 + (2 ^ 64 - 9 + n.toNat) by omega]

def compared (s : State) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 .x2) (~~~(8 : Addr)) true).2).advancePC

theorem compare_effect (base : Addr) (s : State) :
    (program base).evalInst compare s = compared s := rfl

theorem branchWord_effect (base : Addr) (s : State) :
    (program base).evalInst branchToBytes (compared s) =
      if s.readReg64 .x2 < 8 then (compared s).setPC (s.pc + 24) else (compared s).setPC (s.pc + 8) := by
  simp only [Program.evalInst, execInstWithSvc, branchToBytes, ConditionHolds, compared,
    State.setPC, State.setPState, State.advancePC, carry_for_eight]
  simp [BitVec.add_assoc]

private theorem add_sub_imm (n imm : Addr) :
    (AddWithCarry64 n (~~~imm) true).1 = n - imm := by
  change (1#65 + ((~~~imm).zeroExtend 65 + n.zeroExtend 65)).truncate 64 = n - imm
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate,
    BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have nBound := n.isLt
  have iBound := imm.isLt
  omega

theorem subEight_effect (base : Addr) (s : State) :
    (program base).evalInst subEight s =
      (s.writeReg64 .x2 (s.readReg64 .x2 - 8)).advancePC := by
  change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2) (~~~(8 : Addr)) true).1).advancePC = _
  rw [add_sub_imm]

theorem subOne_effect (base : Addr) (s : State) :
    (program base).evalInst subOne s =
      (s.writeReg64 .x2 (s.readReg64 .x2 - 1)).advancePC := by
  change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2) (~~~(1 : Addr)) true).1).advancePC = _
  rw [add_sub_imm]

theorem wordBack_effect (base : Addr) (s : State) :
    (program base).evalInst wordBack s = s.setPC (s.pc - 20) := by
  simp only [Program.evalInst, execInstWithSvc, wordBack, BitVec.sub_eq_add_neg]

theorem byteBack_effect (base : Addr) (s : State) :
    (program base).evalInst byteBack s = s.setPC (s.pc - 16) := by
  simp only [Program.evalInst, execInstWithSvc, byteBack, BitVec.sub_eq_add_neg]

theorem branchByte_effect (base : Addr) (s : State) :
    (program base).evalInst branchToRet s =
      if s.readReg64 .x2 = 0 then s.setPC (s.pc + 20) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, branchToRet, State.readReg]

theorem ret_effect (base : Addr) (s : State) :
    (program base).evalInst ret s = s.setPC (s.readReg64 .lr) := rfl

theorem loadWord_effect (base : Addr) (s : State) (granted : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst loadWord s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg .W64 .x3 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, loadWord, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, granted, Memory.readSized]

theorem loadByte_effect (base : Addr) (s : State) (granted : s.mem.canRead (s.readReg64 .x1) 1 = true) :
    (program base).evalInst loadByte s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg .W32 .x3
        ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, loadByte, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, granted, Memory.readSized]

theorem storeWord_effect (base : Addr) (s : State) (granted : s.mem.canWrite (s.readReg64 .x0) 8 = true) :
    (program base).evalInst storeWord s =
      ((s.setMem (s.mem.write64 (s.readReg64 .x0) (s.readReg64 .x3))).writeReg64 .x0
        (s.readReg64 .x0 + 8)).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 8 = true at granted
  simp [Program.evalInst, execInstWithSvc, storeWord, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, granted, Memory.writeSized, State.readReg64]

theorem storeByte_effect (base : Addr) (s : State) (granted : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    (program base).evalInst storeByte s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x0) ((s.readReg64 .x3).truncate 8))).writeReg64 .x0
        (s.readReg64 .x0 + 1)).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at granted
  simp [Program.evalInst, execInstWithSvc, storeByte, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, granted, Memory.writeSized, State.readReg64]

end Discv5.Copy.ARM64
