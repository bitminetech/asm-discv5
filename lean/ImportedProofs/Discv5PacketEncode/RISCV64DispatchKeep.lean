import Proofs.Discv5PacketEncodeRISCV64Record
import ImportedProofs.Discv5PacketEncode.RISCV64RegKeep
import ImportedProofs.Discv5PacketEncode.RISCV64FieldRun
import ImportedProofs.Discv5PacketEncode.ParentFrame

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

theorem jump_keep (dest ret : Address) : Preserved s (dispatchTo s dest ret) := by
  constructor <;> simp [dispatchTo,read_put_other]

theorem Filling.preserved {t : Machine} (run : Filling s t) : Preserved s t := by
  induction run with
  | start => exact .refl _
  | dst _ _ _ ih | src _ _ _ ih | count _ _ _ ih =>
    apply ih.trans
    constructor <;> simp [advanceData,read_put_other]

theorem record_keep (head off len : Address) :
    Preserved s (recordArgs s base head off len) := by
  constructor <;> simp [recordArgs,record2,record1,record0,advanceData,read_put_other]

theorem sequence_keep (v : Address) : Preserved s (sequenceArgs s base v) := by
  constructor <;> simp [sequenceArgs,sequenceRead,advanceData,read_put_other]

end Discv5.PacketEncode.RISCV64
