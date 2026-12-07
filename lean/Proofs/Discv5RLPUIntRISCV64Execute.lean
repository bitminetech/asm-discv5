import Proofs.Discv5RLPUIntRISCV64Fetch
import Proofs.Discv5LogDistanceRISCV64Arithmetic
import Proofs.Discv5RLPUInt
import Proofs.Discv5StoreBE

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement OrdinaryByteWrite patchRAM registerByteWrite)

theorem limit (s : Machine) :
    (execute_ITYPE 128 (.Regidx 0) (.Regidx 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 128#64) := rfl

theorem reset_count (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 0#64) := rfl

theorem increment_pointer (s : Machine) (a : Address) (known : s.regs.get? .x10 = some a) :
    (execute_ITYPE 1 (.Regidx 10) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem increment_count (s : Machine) (a : Address) (known : s.regs.get? .x6 = some a) :
    (execute_ITYPE 1 (.Regidx 6) (.Regidx 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem add_tag_offset (s : Machine) (a : Address) (known : s.regs.get? .x6 = some a) :
    (execute_ITYPE 128 (.Regidx 6) (.Regidx 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 (a + 128#64)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem decrement_shift (s : Machine) (a : Address) (known : s.regs.get? .x7 = some a) :
    (execute_ITYPE (-8) (.Regidx 7) (.Regidx 7) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 (a - 8#64)) := by
  have read : (rX_bits (.Regidx 7)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem move_length (s : Machine) (a : Address) (value : s.regs.get? .x11 = some a) :
    (execute_RTYPE (.Regidx 11) (.Regidx 0) (.Regidx 7) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x7 a) := by
  have zero : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a value]
  simp only [execute_RTYPE, run_bind, zero, read, run_pure, BitVec.zero_add]
  rfl

theorem count_shift (s : Machine) (a : Address) (value : s.regs.get? .x7 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 7) (.Regidx 7) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x7 (a >>> 8)) := by
  have read : (rX_bits (.Regidx 7)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a value]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem scale_shift (s : Machine) (a : Address) (value : s.regs.get? .x6 = some a) :
    (execute_SHIFTIOP 3 (.Regidx 6) (.Regidx 7) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x7 (a <<< 3)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a value]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem shift_length (s : Machine) (n value : Address)
    (count : s.regs.get? .x7 = some n) (input : s.regs.get? .x11 = some value) :
    (execute_RTYPE (.Regidx 7) (.Regidx 11) (.Regidx 28) .SRL).run s =
      .ok (.Retire_Success ()) (put s .x28 (value >>> (n.toNat % 64))) := by
  have readCount : (rX_bits (.Regidx 7)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 n count]
  have readValue : (rX_bits (.Regidx 11)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 value input]
  simp only [execute_RTYPE, run_bind, readCount, readValue, run_pure]
  rfl

theorem branch_nonzero (s : Machine) (pc value : Address) (offset : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (known : s.regs.get? .x7 = some value)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE offset (.Regidx 0#5) (.Regidx 7#5) .BNE).run s =
      .ok (.Retire_Success ()) (if value = 0#64 then s
        else put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have read : (rX_bits (.Regidx 7#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 value known]
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : value = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero, RETIRE_SUCCESS,
      take, branch]

theorem branch_input (s : Machine) (pc value : Address) (offset : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (known : s.regs.get? .x11 = some value)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE offset (.Regidx 0#5) (.Regidx 11#5) .BNE).run s =
      .ok (.Retire_Success ()) (if value = 0#64 then s
        else put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 value known]
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : value = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero, RETIRE_SUCCESS,
      take, branch]

theorem branch_shortness (s : Machine) (pc value max : Address) (offset : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (index : s.regs.get? .x5 = some value)
    (limit : s.regs.get? .x11 = some max)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE offset (.Regidx 5#5) (.Regidx 11#5) .BGEU).run s =
      .ok (.Retire_Success ()) (if ¬max.toNat < value.toNat
        then put s .nextPC (pc + sign_extend (m := 64) offset) else s) := by
  have read1 : (rX_bits (.Regidx 5#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 value index]
  have read2 : (rX_bits (.Regidx 11#5)).run s = .ok max s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 max limit]
  have branch := permit_jump s _ aligned compressed
  by_cases take : value.toNat ≤ max.toNat <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read1, read2, RETIRE_SUCCESS,
      zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ule, Nat.not_lt, take, branch]


theorem store_128 {s : RAMMachine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE 0 (.Regidx 5) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 data source]
  have writes := registerByteWrite ram pointer (data.truncate 8)
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [low, writes]
  rfl

theorem store_input {s : RAMMachine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x11 = some data) :
    (execute_STORE 0 (.Regidx 11) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 data source]
  have writes := registerByteWrite ram pointer (data.truncate 8)
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [low, writes]
  rfl

theorem store_length_byte {s : RAMMachine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x28 = some data) :
    (execute_STORE 0 (.Regidx 28) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 data source]
  have writes := registerByteWrite ram pointer (data.truncate 8)
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [low, writes]
  rfl

theorem bitLength_shift (value : BitVec 64) (n : Nat) :
    Discv5.LogDistance.bitLength (value >>> n) = Discv5.LogDistance.bitLength value - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 = Nat.succ n from rfl, BitVec.shiftRight_add value n 1,
      Discv5.LogDistance.RISCV64.shiftDown_bitLength, ih]
    omega

theorem lengthBytes_shift (value : BitVec 64) : lengthBytes (value >>> 8) = lengthBytes value - 1 := by
  unfold lengthBytes Discv5.RLPHeader.lengthBytes
  rw [bitLength_shift]
  omega

theorem lengthBytes_zero (value : BitVec 64) : lengthBytes value = 0 ↔ value = 0#64 := by
  unfold lengthBytes Discv5.RLPHeader.lengthBytes
  have bound : Discv5.LogDistance.bitLength value ≤ 64 := Discv5.LogDistance.bitLength_bound value 64
  have zero := Discv5.LogDistance.bitLength_zero_iff value
  constructor
  · intro h
    exact zero.mp (by omega)
  · intro h
    rw [zero.mpr h]

end Discv5.RLPUInt.RISCV64
