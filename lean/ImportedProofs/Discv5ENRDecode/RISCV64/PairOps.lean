import ImportedProofs.Discv5ENRDecode.RISCV64.PairLimit

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable (s : CPU) (d x y : Reg)

theorem mul_step :
    (LocalOp.common (.core (.mul false d x y))).step s =
    (s.advance 4).put d (s.reg x * s.reg y) := rfl

theorem mul_operands : (LocalOp.common (.core (.mul false d x y))).operands s = [] := rfl
theorem mul_width : (LocalOp.common (.core (.mul false d x y))).width = 4 := rfl
theorem mul_aligned : (LocalOp.common (.core (.mul false d x y))).halfRead s := trivial

theorem sub_step :
    (LocalOp.hmac (.sub d x y)).step s = (s.advance 4).put d (s.reg x - s.reg y) := rfl

theorem sub_operands : (LocalOp.hmac (.sub d x y)).operands s = [] := rfl
theorem sub_width : (LocalOp.hmac (.sub d x y)).width = 4 := rfl
theorem sub_aligned : (LocalOp.hmac (.sub d x y)).halfRead s := trivial

end Discv5.ENRDecode.RISCV64
