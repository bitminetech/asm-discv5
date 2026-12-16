import ImportedProofs.Discv5PacketEncode.RISCV64HeaderFetch
import ImportedProofs.Discv5PacketEncode.RISCV64CheckCost

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


variable {u : Machine} {flag len n message cap : Address}

theorem auth_fetches (flag : Address) (n : Address)
    : fetches (authTrace linked base s flag n) = fetches (authTrace linked base u flag n) := by
  simp only [authTrace,flagTrace,handshakeTrace]
  repeat' first | split | rfl

theorem sizing_fetches (flag len : Address) (message cap : Address)
    : fetches (sizingTrace linked base s flag len message cap) =
      fetches (sizingTrace linked base u flag len message cap) := by
  simp only [sizingTrace,totalTrace,capacityTrace,bytesNeeded]
  repeat' first | split | rfl

end Discv5.PacketEncode.RISCV64
