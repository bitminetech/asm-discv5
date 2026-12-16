import Proofs.Discv5NodesRecordARM64ScanLoop

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

theorem requested_run {l : Layout} {q : Request} {r : ENRDecode.CheckedRecord}
    {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 65 s)
    (request : s.readReg64 (.gpr 20) = l.request.base)
    (count : s.mem.canRead (l.request.base+136#64) 1 = true)
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      s.mem.canRead a 2 = true)
    (result : DistanceScan l s.mem.read8 q r (s.readReg64 .x0)) :
    ∃ reads t, let tr := scanStartTrace initial.pc l.request.base ++
        scanTrace initial.pc reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ Replay initial.pc (continuation initial) s tr t ∧ tr.length ≤ 21 ∧
      Cursor initial (scanExit (requested q (decodedId r))) t ∧ scanFrame t = scanFrame s ∧
      ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  obtain ⟨reads,publicReads,scan,bound,permissions⟩ := result.scan
  obtain ⟨start,cur⟩ := scan_start entry cursor request count
  obtain ⟨t,run,done,frame⟩ := scan_run entry scan cur rfl rfl rfl rfl
    (fun a ha => halfwords a (permissions a ha).1 (permissions a ha).2)
  refine ⟨reads,t,publicReads,start.append run,?_,done,frame,permissions⟩
  rw [List.length_append]
  have := scan_bound initial.pc reads (requested q (decodedId r))
  change 2 + _ ≤ 21
  omega

end Discv5.NodesRecord.ARM64
