import Proofs.ARM64.ImportedAccess
import ImportedProofs.Discv5PacketEncode.ARM64HeaderBlock
import ImportedProofs.Discv5PacketEncode.Touch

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

def touches (inst : State × Instr) : List Touch :=
  (Crypto.ARM64.Imported.dataAccesses inst.2 inst.1).map
    (fun a => .data a.write a.address a.bytes)

def localData (ops : LocalTrace) : List Touch := ops.flatMap touches

theorem localData_append (xs ys : LocalTrace) :
    localData (xs ++ ys) = localData xs ++ localData ys :=
  List.flatMap_append

end Discv5.PacketEncode.ARM64
