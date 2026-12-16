import ImportedProofs.Discv5PacketEncode.ARM64Supply
import ImportedProofs.Discv5PacketEncode.ARM64Operand

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


def supplyData (l : Layout) (f : Discv5.PacketEncode.Frame) : Supply → List Touch
  | .plain => [.data true (l.head + 544#64) 8,
      .data true (l.head + 528#64) 8,
      .data true (l.head + 536#64) 8,
      .data true (f.workingSP + 16#64) 8,
      .data true (f.workingSP + 0#64) 8,
      .data true (f.workingSP + 8#64) 8,
      .data true (f.workingSP + 536#64) 8,
      .data true (f.workingSP + 520#64) 8,
      .data true (f.workingSP + 528#64) 8]
  | .iv => [.data true (l.packet.base + 8#64) 8,
      .data true (l.packet.base + 16#64) 8]
  | .masked => []
  | .sealedBody => [.data false (f.workingSP + 1056#64) 8]

theorem SupplyBlock.data {j e} {t : State}
    (run : SupplyBlock base p calls l f i a j s e t) :
    localData e.localOps = supplyData l f j := by
  rw [run.ops]
  cases j with
  | plain =>
    change [Touch.data true (s.readReg64 (.gpr 19) + 544#64) 8,
      Touch.data true (s.readReg64 (.gpr 19) + 528#64) 8,
      Touch.data true (s.readReg64 (.gpr 19) + 536#64) 8,
      Touch.data true (s.sp + 16#64) 8,
      Touch.data true (s.sp + 0#64) 8,
      Touch.data true (s.sp + 8#64) 8,
      Touch.data true (s.sp + 536#64) 8,
      Touch.data true (s.sp + 520#64) 8,
      Touch.data true (s.sp + 528#64) 8] = _
    rw [run.regs.head,run.stack]; rfl
  | iv =>
    change [Touch.data true (s.readReg64 (.gpr 23) + 8#64) 8,
      Touch.data true (s.readReg64 (.gpr 23) + 16#64) 8] = _
    rw [run.regs.out]; rfl
  | masked => rfl
  | sealedBody =>
    change [Touch.data false (s.sp + 1040#64 + 16#64) 8] = _
    simp [supplyData,run.stack,BitVec.add_assoc]

end Discv5.PacketEncode.ARM64
