import Proofs.Discv5CopyRISCV64Contract
import Proofs.Discv5StoreBERISCV64Contract
import ImportedProofs.Discv5PacketEncode.RISCV64PathUnique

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


theorem BlockReplay.unique {t u : Machine} {e d : BlockTrace}
    (one : BlockReplay linked p base stop s e t)
    (two : BlockReplay linked p base stop s d u)
    (size : e.localOps.length = d.localOps.length)
    (site : e.childKey = d.childKey) : t = u := by
  cases one with
  | straight path =>
    cases two with
    | straight path' => exact (path.same_length path' size).1
    | _ => cases site
  | copy path left =>
    cases two with
    | copy path' right =>
      cases (path.same_length path' size).1
      exact (Copy.RISCV64.retires_first_unique left.run.retires right.run.retires
      left.run.returns right.run.returns left.run.first right.run.first).1
    | _ => cases site
  | sequence path left =>
    cases two with
    | sequence path' right =>
      cases (path.same_length path' size).1
      exact (StoreBE.RISCV64.retires_first_unique left.run.retires right.run.retires
      left.run.returns right.run.returns left.run.first right.run.first).1
    | _ => cases site

end Discv5.PacketEncode.RISCV64
