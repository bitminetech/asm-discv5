import Proofs.Discv5NodesRecordX86_64DistancePlatform
import Proofs.Discv5NodesRecordX86_64Requested
import Proofs.Discv5NodesRecordX86_64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Exit
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}


variable {i j : Site} {t : Cpu}

theorem Checkpoint.after_scan (resume : Checkpoint d s u r i)
    (fixed : scanFrame t = scanFrame u)
    (cursor : Cursor s j t) :
    Checkpoint d s t r j := by
  simp only [scanFrame,Prod.mk.injEq] at fixed
  obtain ⟨mem,sp,req,row,_,work,platform⟩ := fixed
  refine ⟨resume.ok,?_,?_,cursor.pc,cursor.live,sp.trans resume.sp,?_,
    work.trans resume.work,req.trans resume.request,row.trans resume.lookup,(platform_of_node platform).trans resume.platform⟩
  · rw [mem]
    exact resume.resident
  · exact ⟨fun a h => by rw [mem]; exact resume.retained.cells a h⟩
  · rw [← resume.result]
    simp only [reader,OnAddNode.Reader.endpoint,mem]

theorem Checkpoint.scan (resume : Checkpoint d s u r 52)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {q : Request}
    (exit : canonical (sitePC s.rip 96) = true)
    (hitPC : canonical (sitePC s.rip 62) = true) (back : canonical (sitePC s.rip 54) = true)
    (result : DistanceScan l u.mem.read q r u.regs.rax) :
    ∃ reads t, let tr := scanStartTrace s.rip l.request.base ++
        scanTrace s.rip reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ Replay s.rip (continuation s) u tr t ∧ tr.length ≤ 28 ∧
      Checkpoint d s t r (scanExit (requested q (decodedId r))) ∧ t.mem = u.mem ∧
      ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  have cursor : Cursor s 52 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨reads,t,publicReads,run,steps,next,fixed,access⟩ :=
    requested_run h.save cursor resume.request exit hitPC back result
  exact ⟨reads,t,publicReads,run,steps,resume.after_scan fixed next,congrArg Prod.fst fixed,access⟩

end Discv5.NodesRecord.X86_64
