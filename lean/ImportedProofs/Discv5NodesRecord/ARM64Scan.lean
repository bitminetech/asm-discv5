import Proofs.Discv5NodesRecordARM64DistancePlatform
import Proofs.Discv5NodesRecordARM64Requested
import Proofs.Discv5NodesRecordARM64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Exit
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

theorem Checkpoint.after_scan (resume : Checkpoint d s u r i)
    (fixed : scanFrame t = scanFrame u)
    (cursor : Cursor s j t) :
    Checkpoint d s t r j := by
  simp only [scanFrame,Prod.mk.injEq] at fixed
  obtain ⟨mem,sp,x18,req,row,_,work,platform⟩ := fixed
  refine ⟨resume.ok,?_,?_,?_,cursor.pc,cursor.live,sp.trans resume.sp,?_,
    work.trans resume.work,req.trans resume.request,row.trans resume.lookup,platform.trans resume.platform,x18.trans resume.fixed,by
      rw [mem]; exact resume.reads⟩
  · rw [mem]; exact resume.staging
  · rw [mem]
    exact resume.resident
  · exact ⟨fun a h => by rw [mem]; exact resume.retained.cells a h,
      fun a => by rw [mem]; exact resume.retained.perm a⟩
  · rw [← resume.result]
    simp only [reader,OnAddNode.Reader.endpoint,mem]

theorem Checkpoint.scan (resume : Checkpoint d s u r 65)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {q : Request}
    (count : u.mem.canRead (l.request.base+136#64) 1 = true)
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      u.mem.canRead a 2 = true)
    (result : DistanceScan l u.mem.read8 q r (u.readReg64 .x0)) :
    ∃ reads t, let tr := scanStartTrace s.pc l.request.base ++
        scanTrace s.pc reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ Replay s.pc (continuation s) u tr t ∧ tr.length ≤ 21 ∧
      Checkpoint d s t r (scanExit (requested q (decodedId r))) ∧ t.mem = u.mem ∧
      ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  have cursor : Cursor s 65 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨reads,t,publicReads,run,steps,next,fixed,access⟩ :=
    requested_run h.save cursor resume.request count halfwords result
  exact ⟨reads,t,publicReads,run,steps,resume.after_scan fixed next,congrArg Prod.fst fixed,access⟩

end Discv5.NodesRecord.ARM64
