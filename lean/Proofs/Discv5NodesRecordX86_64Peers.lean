import Proofs.Discv5NodesRecordPeers
import Proofs.Discv5OnAddNodeX86_64Snapshot
import Models.Discv5CandidateInsertX86_64Boundary
import Requirements.Discv5CandidateFindX86_64
import Requirements.Discv5CandidateInsertX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open Discv5.CandidateInsert.X86_64 (identifier readNode active)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable (s : Cpu)

theorem peer_identifier (a : Address) : identifier s.mem a = (reader s).node a := by
  exact packed_node (reader s) a

theorem peer_read (a : Address) : readNode s.mem a = peerAt (reader s) a := by
  rw [readNode,peer_identifier]
  rfl

theorem active_read : active s s = peers (reader s) (CandidateInsert.X86_64.lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  rw [CandidateInsert.X86_64.readSlot,peer_read]
  rfl

theorem insertion_read : CandidateInsert.X86_64.result s =
    insertion (reader s) (CandidateInsert.X86_64.localId s)
      (CandidateInsert.X86_64.lookup s) (CandidateInsert.X86_64.node s) := by
  rw [CandidateInsert.X86_64.result,peer_identifier,peer_identifier,peer_read,active_read]
  rfl

end Discv5.NodesRecord.X86_64
