import Proofs.Discv5NodesRecordBorrow
import Proofs.Discv5NodesRecordARM64Table
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5CandidateFindARM64Boundary

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {s u t : State}

theorem find_spill (v : l.Valid) (target : l.target = .arm64)
    (sp : u.sp = l.childSP) :
    OnAddNode.Inside (CandidateFind.ARM64.stack u) l.childStack := by
  rw [CandidateFind.ARM64.stack,sp]
  exact Layout.child_loan (n := 96) v (by rw [target]; decide)

theorem find_frame {trace : List Discv5.Bucket.ARM64.Access}
    (proof : CandidateFind.ARM64.CheckedCompare) (v : l.Valid) (target : l.target = .arm64)
    (sp : u.sp = l.childSP) (keep : Retained l s u)
    (entry : CandidateFind.ARM64.Entry u) (done : CandidateFind.ARM64.Completed u t trace) :
    Retained l s t ∧ DataSame l (reader t) (reader u) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine u := by
  have restored := (CandidateFind.ARM64.post proof entry done).2.1
  have outside := CandidateFind.ARM64.outside_post entry restored
  have inside := (find_spill v target sp).2
  refine ⟨⟨fun a out => (outside a (fun h => out.decoder (inside a h))).trans (keep.cells a out),
    fun a => (CandidateFind.ARM64.perm_post restored a).trans (keep.perm a)⟩,
    ?_,restored.preserved.ambient⟩
  intro a hit
  change t.mem.read8 a = u.mem.read8 a
  rw [Memory.read8,Memory.read8,outside a (fun h => hit.child v (inside a h))]

end Discv5.NodesRecord.ARM64
