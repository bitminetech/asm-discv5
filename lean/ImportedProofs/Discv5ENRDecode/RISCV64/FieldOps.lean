import ImportedProofs.Discv5ENRDecode.RISCV64.PairRun

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable (s : CPU) (d x : Reg) (imm : BitVec 12) (a : Addr)

theorem ori_step : (LocalOp.ori d x imm).step s =
    (s.advance 4).put d (s.reg x ||| imm.signExtend 64) := rfl
theorem ori_data : (LocalOp.ori d x imm).operands s = [] := rfl
theorem ori_align : (LocalOp.ori d x imm).halfRead s := trivial
theorem ori_width : (LocalOp.ori d x imm).width = 4 := rfl

theorem word_step : (LocalOp.common (.loadUnsignedWord d x a)).step s =
    (s.advance 4).put d ((s.mem.read32 (s.reg x + a)).zeroExtend 64) := rfl
theorem word_data : (LocalOp.common (.loadUnsignedWord d x a)).operands s =
    [.read (s.reg x + a) .word] := rfl
theorem word_align : (LocalOp.common (.loadUnsignedWord d x a)).halfRead s := trivial
theorem word_width : (LocalOp.common (.loadUnsignedWord d x a)).width = 4 := rfl

theorem half_step : (LocalOp.half d x imm).step s =
    (s.advance 4).put d ((readValue s.mem (s.reg x + imm.signExtend 64) 2).zeroExtend 64) := rfl
theorem half_data : (LocalOp.half d x imm).operands s =
    [.read (s.reg x + imm.signExtend 64) .byte, .read (s.reg x + imm.signExtend 64 + 1) .byte] := rfl
theorem half_align : (LocalOp.half d x imm).halfRead s ↔
    (s.reg x + imm.signExtend 64).toNat % 2 = 0 ∧ s.mem.canRead (s.reg x + imm.signExtend 64) 2 = true := Iff.rfl
theorem half_width : (LocalOp.half d x imm).width = 4 := rfl

end Discv5.ENRDecode.RISCV64
