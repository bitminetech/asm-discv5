import Proofs.Discv5NodesRecordBorrow
import Proofs.Discv5NodesRecordX86_64Table
import Proofs.Discv5NodesRecordX86_64Return

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {d : Descriptor l} {s u t : Cpu}

theorem find_spill (v : l.Valid) (target : l.target = .x86_64)
    (sp : u.regs.rsp = l.childSP) :
    OnAddNode.Inside (CandidateFind.X86_64.stack u) l.childStack := by
  rw [CandidateFind.X86_64.stack,sp]
  exact Layout.child_loan (n := 64) v (by rw [target]; decide)

theorem find_frame (v : l.Valid) (target : l.target = .x86_64)
    (sp : u.regs.rsp = l.childSP) (keep : Retained d s u)
    (outside : CandidateFind.X86_64.Frame u t.mem)
    (ambient : CandidateFind.X86_64.ambient t = CandidateFind.X86_64.ambient u) :
    Retained d s t ∧ DataSame l (reader t) (reader u) ∧
      NodeAdd.X86_64.platformState t = NodeAdd.X86_64.platformState u := by
  have inside := (find_spill v target sp).2
  refine ⟨⟨fun a out => (outside a (fun h => out.decoder (inside a h))).trans (keep.cells a out)⟩,
    fun a hit => outside a (fun h => hit.child v (inside a h)),?_⟩
  have eq := congrArg NodeAdd.X86_64.platformState ambient
  exact eq

end Discv5.NodesRecord.X86_64
