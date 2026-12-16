import Equal.Discv5SendPacketRISCV64
import ImportedProofs.Discv5SendMessage.RISCV64Fixed

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open PacketEncode.RISCV64 (fixedRegs)

theorem queue_fixed {base actual} {t : Machine} {trace}
    (entry : SendPacket.RISCV64.Entry p actual s base)
    (run : SendPacket.RISCV64.Completed base s t trace) :
    fixedRegs t = fixedRegs s := by
  have keep := RISCV64.discv5_send_packet.equal.effects _ _ _ _ _ _ entry run
  exact Prod.ext (keep.registers .x3 (by decide)) (keep.registers .x4 (by decide))

end Discv5.SendMessage.RISCV64
