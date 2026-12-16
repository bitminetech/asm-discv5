import Proofs.Discv5NodesRecordPeers
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import Models.Discv5CandidateInsertRISCV64Boundary
import Requirements.Discv5CandidateFindRISCV64
import Requirements.Discv5CandidateInsertRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.CandidateInsert.RISCV64 (identifier readNode active)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable (p : Placement) (s : Machine)

theorem peer_identifier (a : Address) : identifier (view p s) a = (reader p s).node a := by
  exact packed_node (reader p s) a

theorem peer_read (a : Address) : readNode (view p s) a = peerAt (reader p s) a := by
  rw [readNode,peer_identifier]
  rfl

theorem active_read : active p s s = peers (reader p s) (CandidateInsert.RISCV64.lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  rw [CandidateInsert.RISCV64.readSlot,peer_read]
  rfl

theorem insertion_read : CandidateInsert.RISCV64.result p s =
    insertion (reader p s) (CandidateInsert.RISCV64.localId p s)
      (CandidateInsert.RISCV64.lookup s) (CandidateInsert.RISCV64.node s) := by
  rw [CandidateInsert.RISCV64.result,peer_identifier,peer_identifier,peer_read,active_read]
  rfl

end Discv5.NodesRecord.RISCV64
