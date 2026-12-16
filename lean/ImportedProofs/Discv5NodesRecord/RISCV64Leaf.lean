import Proofs.Discv5NodesRecordRISCV64SelfLoan
import Proofs.Discv5NodesRecordRISCV64DistancePlatform
import Proofs.Discv5NodesRecordRISCV64Requested
import Proofs.Discv5NodesRecordRISCV64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Scan
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordRISCV64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}


variable {i j : SiteIndex} {t : Machine}

theorem equal_fixed (keep : Discv5.Model.ByteEqual.RISCV64.Preserves u t) :
    scanFrame t = scanFrame u := by
  unfold scanFrame spare
  rw [keep.registers .x2 rfl,keep.registers .x18 rfl,
    keep.registers .x19 rfl,keep.registers .x26 rfl,
    keep.registers .x8 rfl,
      keep.registers .x9 rfl,
      keep.registers .x21 rfl,
      keep.registers .x22 rfl,
      keep.registers .x23 rfl,
      keep.registers .x24 rfl,
      keep.registers .x25 rfl,
      keep.registers .x27 rfl,keep.registers .x13 rfl,keep.registers .x14 rfl]

theorem Checkpoint.ready (resume : Checkpoint d p base s u r i)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) :
    Ready p t base (link s) :=
  h.ready (after_local resume.live kept mem) (image_same (resume.retained.image h loan) mem)

end Discv5.NodesRecord.RISCV64
