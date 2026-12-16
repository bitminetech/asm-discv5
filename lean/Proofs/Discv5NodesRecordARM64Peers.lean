import Proofs.Discv5NodesRecordPeers
import Proofs.Discv5OnAddNodeARM64Snapshot
import Proofs.Discv5CandidateInsertARM64Identifier
import Requirements.Discv5CandidateFindARM64
import Requirements.Discv5CandidateInsertARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Discv5.CandidateInsert.ARM64 (identifier readNode active)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable (s : State)

theorem peer_identifier (a : Address) : identifier s.mem a = (reader s).node a := by
  apply id_ext
  intro i hi
  exact (CandidateInsert.ARM64.identifier_byte s.mem a ⟨i,hi⟩).trans
    ((reader s).network a i hi).symm

private theorem peer_bytes (m : Memory) (a : Address) (n : Nat) :
    Copy.ARM64.readBytes m a n = OnAddNode.observeBytes m.read8 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Copy.ARM64.readBytes,OnAddNode.observe_succ,ih]
    rfl

theorem peer_read (a : Address) : readNode s.mem a = peerAt (reader s) a := by
  rw [readNode,peer_identifier,peer_bytes]
  rfl

theorem active_read : active s = peers (reader s) (CandidateInsert.ARM64.lookup s) := by
  unfold active peers
  apply List.map_congr_left
  intro i _
  rw [CandidateInsert.ARM64.readSlot,peer_read]
  rfl

theorem insertion_read : CandidateInsert.ARM64.result s =
    insertion (reader s) (CandidateInsert.ARM64.localId s)
      (CandidateInsert.ARM64.lookup s) (CandidateInsert.ARM64.node s) := by
  rw [CandidateInsert.ARM64.result,peer_identifier,peer_identifier,peer_read,active_read]
  rfl

end Discv5.NodesRecord.ARM64
