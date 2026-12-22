import ImportedProofs.Secp256k1Sign.DatagramFamilyARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

theorem put_word (s : State) (d : Reg) (r : BitVec 5) (off : BitVec 64)
    (write : s.mem.canWrite (s.readReg64 (.gpr r) + off) 8 = true) :
    runDecoded [.str .X64 d (.Offset (.gpr r) off)] s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr r) + off) (s.readReg64 d))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]


def clear : List Instr :=
  [.str .W32 .xzr (.Offset (.gpr 28) 52),.str .X64 .xzr (.Offset (.gpr 28) 56)]

theorem clear_decoded (l : LinkLayout) : block l .clear = clear := rfl

theorem clear_effect (s : State)
    (lo : s.mem.canWrite (s.readReg64 (.gpr 28) + 52) 4 = true)
    (hi : (s.mem.write32 (s.readReg64 (.gpr 28) + 52) 0).canWrite
      (s.readReg64 (.gpr 28) + 56) 8 = true) :
    let p := s.readReg64 (.gpr 28)
    runDecoded clear s =
      (s.setMem ((s.mem.write32 (p + 52) 0).write64 (p + 56) 0)).advancePC.advancePC := by
  have first : runDecoded [.str .W32 .xzr (.Offset (.gpr 28) 52)] s =
      (s.setMem (s.mem.write32 (s.readReg64 (.gpr 28) + 52) 0)).advancePC := by
    simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.writeSized]
    intro denied
    exact Bool.noConfusion (lo.symm.trans denied)
  rw [clear,run_cons,first,put_word _ .xzr 28 56 hi]
  rfl

end Discv5.OnDatagram.ARM64
