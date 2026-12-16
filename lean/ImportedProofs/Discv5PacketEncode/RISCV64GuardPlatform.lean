import ImportedProofs.Discv5PacketEncode.RISCV64Platform
import ImportedProofs.Discv5PacketEncode.RISCV64Checked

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


open Discv5.LogDistance.RISCV64 (link)

theorem checked_fixed (entry : SaveEntry linked p s base (link s))
    (data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    (route : Routing (initialArgs p base l s i) (checkedState linked p base l s i)) :
    fixedRegs (checkedState linked p base l s i) = fixedRegs s :=
  route.fixed.trans (entry_path entry data).2.2.1.fixed

end Discv5.PacketEncode.RISCV64
