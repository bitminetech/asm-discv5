import Models.Discv5ZeroARM64
import Reference.Discv5Zero

namespace Discv5.Zero.ARM64

open Arm64

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem image_fetch {base : Addr} {memory : Arm64.Memory} (loaded : ImageLoaded base memory) (i : Fin 10) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) = some instructions[i.val]! := by
  have decoding : ∀ j : Fin 10, decode words[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoding i

private theorem wordTrace_length (base dst : Addr) (n : Nat) :
    (wordTrace base dst n).length = 5 * n + 2 := by
  induction n generalizing dst with
  | zero => rfl
  | succ n ih =>
    simp [wordTrace, wordSites, ih]
    omega

private theorem byteTrace_length (base dst : Addr) (n : Nat) :
    (byteTrace base dst n).length = 4 * n + 2 := by
  induction n generalizing dst with
  | zero => rfl
  | succ n ih =>
    simp [byteTrace, byteSites, ih]
    omega

theorem callTrace_length (base dst : Addr) (n : Nat) :
    (callTrace base dst n).length = 5 * (n / 8) + 4 * (n % 8) + 4 := by
  simp [callTrace, wordTrace_length, byteTrace_length]
  omega

private theorem write64_zero (m : Arm64.Memory) (dst : Addr) :
    m.write64 dst 0 = fill m dst 8 := by
  simp only [Memory.write64, fill, List.replicate_succ, List.replicate_zero, Memory.writeBytes, BitVec.add_zero]
  repeat rw [BitVec.add_assoc]
  rfl

theorem writeByte_effect (base : Addr) (s : State) (granted : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    (program base).evalInst storeByte s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x0) 0)).writeReg64 .x0 (s.readReg64 .x0 + 1)).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at granted
  simp [Program.evalInst, execInstWithSvc, storeByte, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, granted, Memory.writeSized, State.readReg64]

theorem writeWord_effect (base : Addr) (s : State) (granted : s.mem.canWrite (s.readReg64 .x0) 8 = true) :
    (program base).evalInst storeWord s =
      ((s.setMem (fill s.mem (s.readReg64 .x0) 8)).writeReg64 .x0 (s.readReg64 .x0 + 8)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x0) 8 then _ else _) = _
  rw [granted]
  change ((s.setMem (s.mem.write64 (s.readReg64 .x0) 0)).writeReg64 .x0
    (s.readReg64 .x0 + 8)).advancePC = _
  exact congrArg (fun mem => ((s.setMem mem).writeReg64 .x0 (s.readReg64 .x0 + 8)).advancePC)
    (write64_zero s.mem (s.readReg64 .x0))

private theorem sum_extended (n i : Addr) :
    (1#65 + ((~~~i).zeroExtend 65 + n.zeroExtend 65)).toNat = 2 ^ 64 - i.toNat + n.toNat := by
  have hn := n.isLt
  have hi := i.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), BitVec.toNat_not]
  omega

private theorem carry_for_eight (n : Addr) :
    (AddWithCarry64 n (~~~(8 : Addr)) true).2.c = decide (8 ≤ n) := by
  change (1#65 + ((~~~(8 : Addr)).zeroExtend 65 + n.zeroExtend 65)).msb = decide (8 ≤ n)
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge, decide_eq_true_eq, sum_extended]
  change 2 * (2 ^ 64 - 8 + n.toNat) ≥ 2 ^ 65 ↔ 8 ≤ n.toNat
  omega

def compared (s : State) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 .x1) (~~~(8 : Addr)) true).2).advancePC

theorem compare_effect (base : Addr) (s : State) :
    (program base).evalInst compare s = compared s := rfl

theorem branchWord_effect (base : Addr) (s : State) :
    (program base).evalInst branchToBytes (compared s) =
      if s.readReg64 .x1 < 8 then (compared s).setPC (s.pc + 20) else (compared s).setPC (s.pc + 8) := by
  simp only [Program.evalInst, execInstWithSvc, branchToBytes, ConditionHolds, compared,
    State.setPC, State.setPState, State.advancePC, carry_for_eight]
  simp [BitVec.add_assoc]

private theorem add_sub_imm (n imm : Addr) :
    (AddWithCarry64 n (~~~imm) true).1 = n - imm := by
  change (1#65 + ((~~~imm).zeroExtend 65 + n.zeroExtend 65)).truncate 64 = n - imm
  apply BitVec.eq_of_toNat_eq
  change (1#65 + ((~~~imm).zeroExtend 65 + n.zeroExtend 65)).toNat % 2 ^ 64 = _
  rw [sum_extended, BitVec.toNat_sub]

theorem subEight_effect (base : Addr) (s : State) :
    (program base).evalInst subEight s =
      (s.writeReg64 .x1 (s.readReg64 .x1 - 8)).advancePC := by
  change (s.writeReg64 .x1 (AddWithCarry64 (s.readReg64 .x1) (~~~(8 : Addr)) true).1).advancePC = _
  rw [add_sub_imm]

theorem subOne_effect (base : Addr) (s : State) :
    (program base).evalInst subOne s =
      (s.writeReg64 .x1 (s.readReg64 .x1 - 1)).advancePC := by
  change (s.writeReg64 .x1 (AddWithCarry64 (s.readReg64 .x1) (~~~(1 : Addr)) true).1).advancePC = _
  rw [add_sub_imm]

theorem wordBack_effect (base : Addr) (s : State) :
    (program base).evalInst wordBack s = s.setPC (s.pc - 16) := by
  simp only [Program.evalInst, execInstWithSvc, wordBack, BitVec.sub_eq_add_neg]

theorem byteBack_effect (base : Addr) (s : State) :
    (program base).evalInst byteBack s = s.setPC (s.pc - 12) := by
  simp only [Program.evalInst, execInstWithSvc, byteBack, BitVec.sub_eq_add_neg]

theorem branchByte_effect (base : Addr) (s : State) :
    (program base).evalInst branchToRet s =
      if s.readReg64 .x1 = 0 then s.setPC (s.pc + 16) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, branchToRet, State.readReg]

theorem ret_effect (base : Addr) (s : State) :
    (program base).evalInst ret s = s.setPC (s.readReg64 .lr) := rfl

end Discv5.Zero.ARM64
