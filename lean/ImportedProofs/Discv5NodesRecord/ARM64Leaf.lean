import Proofs.Discv5NodesRecordARM64SelfLoan
import Proofs.Discv5NodesRecordARM64DistancePlatform
import Proofs.Discv5NodesRecordARM64Requested
import Proofs.Discv5NodesRecordARM64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Scan
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordARM64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}


variable {i j : Site} {t : State}

theorem equal_fixed (keep : Discv5.Model.ByteEqual.ARM64.Preserves u t)
    (same : t.mem = u.mem) (sp : t.sp = u.sp) : scanFrame t = scanFrame u := by
  have extra := congrArg NodeFind.ARM64.keptMachine keep.ambientEq
  change NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine u at extra
  unfold scanFrame
  rw [same,sp,extra]
  simp only [Prod.mk.injEq,true_and,and_true]
  exact ⟨keep.registers 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep.registers 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep.registers 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep.registers 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keep.registers 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem Checkpoint.after_leaf (resume : Checkpoint d s u r i)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (pc : t.pc = sitePC s.pc j) (live : t.status = .Running)
    (fixed : scanFrame t = scanFrame u) : Checkpoint d s t r j := by
  have mem : t.mem = u.mem := congrArg Prod.fst fixed
  exact resume.after_scan fixed ⟨pc,live,by rw [mem]; exact resume.retained.image h loan⟩

end Discv5.NodesRecord.ARM64
