import ImportedProofs.Discv5PacketEncode.X86_64Supply
import ImportedProofs.Discv5PacketEncode.X86_64Operand

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


def supplyData (l : Layout) (f : Discv5.PacketEncode.Frame) : Supply → List Touch
  | .plain => [.data false (f.workingSP + 2344#64) 8,
      .data true (l.head + 544#64) 8,
      .data true (l.head + 528#64) 8,
      .data true (l.head + 536#64) 8,
      .data true (f.workingSP + 16#64) 8,
      .data true (f.workingSP + 0#64) 8,
      .data true (f.workingSP + 8#64) 8,
      .data true (f.workingSP + 536#64) 8,
      .data true (f.workingSP + 520#64) 8,
      .data true (f.workingSP + 528#64) 8,
      .data true (f.workingSP - 8#64) 8]
  | .iv => [.data true (l.packet.base + 8#64) 8,
      .data false (f.workingSP + 2352#64) 8,
      .data true (l.packet.base + 16#64) 8,
      .data true (f.workingSP - 8#64) 8]
  | .masked => [.data false (f.workingSP + 2344#64) 8,
      .data true (f.workingSP - 8#64) 8]
  | .sealedBody => [.data false (f.workingSP + 2360#64) 8,
      .data false (f.workingSP + 1056#64) 8,
      .data true (f.workingSP - 8#64) 8]

theorem SupplyBlock.data {j e} {t : Cpu}
    (run : SupplyBlock base p calls g l f i a j s e t) :
    localData e.localOps = supplyData l f j := by
  rw [run.ops]
  cases j with
  | plain =>
    change [Touch.data false (s.regs.rsp + 0#64 + 2344#64) 8,
      Touch.data true (s.regs.rbx + 0#64 + 544#64) 8,
      Touch.data true (s.regs.rbx + 0#64 + 528#64) 8,
      Touch.data true (s.regs.rbx + 0#64 + 536#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 16#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 0#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 8#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 536#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 520#64) 8,
      Touch.data true (s.regs.rsp + 0#64 + 528#64) 8,
      Touch.data true (s.regs.rsp - 8#64) 8] = _
    simp [supplyData,run.stack,run.regs.head]
  | iv =>
    change [Touch.data true (s.regs.r14 + 0#64 + 8#64) 8,
      Touch.data false (s.regs.rsp + 0#64 + 2352#64) 8,
      Touch.data true (s.regs.r14 + 0#64 + 16#64) 8,
      Touch.data true (s.regs.rsp - 8#64) 8] = _
    simp [supplyData,run.stack,run.regs.out]
  | masked =>
    change [Touch.data false (s.regs.rsp + 0#64 + 2344#64) 8,
      Touch.data true (s.regs.rsp - 8#64) 8] = _
    simp [supplyData,run.stack]
  | sealedBody =>
    change [Touch.data false (s.regs.rsp + 0#64 + 2360#64) 8,
      Touch.data false (s.regs.rsp + 0#64 + 1056#64) 8,
      Touch.data true (s.regs.rsp - 8#64) 8] = _
    simp [supplyData,run.stack]

end Discv5.PacketEncode.X86_64
