import Proofs.Discv5NodesRecordX86_64ScanLoop

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

theorem requested_run {l : Layout} {q : Request} {r : ENRDecode.CheckedRecord}
    {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 52 s)
    (request : s.regs.rbp = l.request.base)
    (exit : canonical (sitePC initial.rip 96) = true)
    (hitPC : canonical (sitePC initial.rip 62) = true) (back : canonical (sitePC initial.rip 54) = true)
    (result : DistanceScan l s.mem.read q r s.regs.rax) :
    ∃ reads t, let tr := scanStartTrace initial.rip l.request.base ++
        scanTrace initial.rip reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ Replay initial.rip (continuation initial) s tr t ∧ tr.length ≤ 28 ∧
      Cursor initial (scanExit (requested q (decodedId r))) t ∧ scanFrame t = scanFrame s ∧
      ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  obtain ⟨reads,publicReads,scan,bound,permissions⟩ := result.scan
  obtain ⟨start,cur⟩ := scan_start entry cursor request
  obtain ⟨t,run,done,frame⟩ := scan_run entry exit hitPC back scan cur rfl rfl rfl rfl
  refine ⟨reads,t,publicReads,start.append run,?_,done,frame,permissions⟩
  rw [List.length_append]
  have := scan_bound initial.rip reads (requested q (decodedId r))
  change 2 + _ ≤ 28
  omega

end Discv5.NodesRecord.X86_64
