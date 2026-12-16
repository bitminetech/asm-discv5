import Proofs.Discv5NodesRecordRISCV64DistancePlatform
import Proofs.Discv5NodesRecordRISCV64Requested
import Proofs.Discv5NodesRecordRISCV64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Exit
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

theorem Checkpoint.after_scan (resume : Checkpoint d p base s u r i)
    (fixed : scanFrame t = scanFrame u)
    (pc : t.regs.get? .PC = some (sitePC base j))
    (kept : Kept u t) (mem : t.mem = u.mem) :
    Checkpoint d p base s t r j := by
  simp only [scanFrame,Prod.mk.injEq] at fixed
  obtain ⟨sp,req,row,work,other⟩ := fixed
  refine ⟨resume.ok,?_,?_,pc,after_local resume.live kept mem,sp.trans resume.sp,?_,
    work.trans resume.work,req.trans resume.request,row.trans resume.lookup,resume.spareReady.of_eq other⟩
  · have eq : view p t = view p u := by simp only [view,mem]
    rw [eq]
    exact resume.resident
  · exact ⟨fun a h => by rw [mem]; exact resume.retained.cells a h⟩
  · rw [← resume.result]
    simp only [reader,OnAddNode.Reader.endpoint,view,mem]

theorem Checkpoint.scan (resume : Checkpoint d p base s u r 80)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {q : Request} {needle : Address}
    (arg : u.regs.get? .x10 = some needle)
    (count : ByteRead p (put u .nextPC (fallPC base 80)) (l.request.base+136#64))
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      ∀ t, Kept u t → t.mem = u.mem → HalfRead p t a)
    (result : DistanceScan l (view p u).byteAt q r needle) :
    ∃ reads t, let tr := scanStartTrace base l.request.base ++
        scanTrace base reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ BodyReplay base (link s) u tr t ∧ tr.length ≤ 21 ∧
      Checkpoint d p base s t r (scanExit (requested q (decodedId r))) ∧ t.mem = u.mem ∧
      ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  have ready (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) : Ready p t base (link s) :=
    h.ready (after_local resume.live kept mem) (image_same (resume.retained.image h loan) mem)
  obtain ⟨reads,t,publicReads,run,steps,pc,kept,mem,fixed,access⟩ :=
    requested_run ready resume.pc resume.request arg count halfwords result
  exact ⟨reads,t,publicReads,run,steps,resume.after_scan fixed pc kept mem,mem,access⟩

end Discv5.NodesRecord.RISCV64
