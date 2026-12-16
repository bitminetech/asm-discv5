import Proofs.Discv5NodesRecordCounter
import Proofs.Discv5NodesRecordARM64Found
import Proofs.Discv5OnAddNodeARM64Snapshot
import Proofs.Discv5NodesRecordARM64Large
import Proofs.Discv5OnAddNodeARM64Readback

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode.ARM64 (reader)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

theorem counted_effect {l : Layout} {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (s : State) (base n : Address)
    (before : peerCount (reader s) l.lookup ≤ 16)
    (data : (reader s).word l.found.base = n) :
    let t := counted l base n s
    lookupAt (reader t) l.lookup =
      {lookupAt (reader s) l.lookup with found := n+1#64} ∧
    (∀ a, ¬l.found.Contains a → t.mem.cells a = s.mem.cells a) ∧ ∀ a, t.mem.perm a = s.mem.perm a := by
  intro t
  have frame : ∀ a, ¬l.found.Contains a → t.mem.cells a = s.mem.cells a := by
    intro a outside
    change (s.mem.write64 l.found.base (n+1#64)).cells a = _
    rw [write64_bytes]
    apply writeBytes_outside
    rintro ⟨j,hj,rfl⟩
    exact outside (Layout.found_byte v slot hj)
  refine ⟨?_,frame,?_⟩
  case refine_2 =>
    intro a
    change (s.mem.write64 l.found.base (n+1#64)).perm a = _
    rw [write64_bytes,writeBytes_perm]
  have old : (lookupAt (reader s) l.lookup).found = n := data
  rw [← old]
  refine counted_lookup (m := reader t) (n := reader s) v slot before ?_ ?_
  · intro a hit outside
    change t.mem.read8 a = s.mem.read8 a
    rw [Memory.read8,Memory.read8,frame a outside]
  · rw [data]
    exact read64_write64 s.mem l.found.base (n+1#64)

end Discv5.NodesRecord.ARM64
