import ImportedProofs.Discv5PacketEncode.RISCV64HeaderBlock
import ImportedProofs.Discv5PacketEncode.Touch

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

open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.LogDistance.RISCV64 (Site)

def atBase (write : Bool) (a : Option Address) (d : Address) (bytes : Nat) : Touch :=
  match a with
  | some addr => .data write (addr + d) bytes
  | none => .unavailable

def touches (step : Machine × Site) : List Touch :=
  match step.2.scalar with
  | .LOAD (d,r,_,_,n) => [atBase false (decodeGPR step.1 r) (d.signExtend 64) n]
  | .STORE (d,_,r,n) => [atBase true (decodeGPR step.1 r) (d.signExtend 64) n]
  | _ => []

def localData (ops : LocalTrace) : List Touch := ops.flatMap touches

theorem localData_append (xs ys : LocalTrace) :
    localData (xs ++ ys) = localData xs ++ localData ys :=
  List.flatMap_append

end Discv5.PacketEncode.RISCV64
