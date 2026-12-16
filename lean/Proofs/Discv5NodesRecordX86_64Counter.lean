import Proofs.Discv5NodesRecordCounter
import Proofs.Discv5NodesRecordX86_64Found
import Proofs.Discv5OnAddNodeX86_64Snapshot
import Proofs.Discv5NodesRecordX86_64Large
import Proofs.Discv5OnAddNodeX86_64Readback

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode.X86_64 (reader)
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

set_option maxHeartbeats 400000
set_option maxRecDepth 12000

private theorem counted_reader {l : Layout} {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (s t : Cpu) (n : Address)
    (before : peerCount (reader s) l.lookup ≤ 16)
    (data : (reader s).word l.found.base = n)
    (after : t.mem.readSize .q l.found.base = n+1#64)
    (frame : ∀ a, ¬l.found.Contains a → t.mem.read a = s.mem.read a) :
    lookupAt (reader t) l.lookup = {lookupAt (reader s) l.lookup with found := n+1#64} := by
  have old : (lookupAt (reader s) l.lookup).found = n := data
  rw [← old]
  refine counted_lookup (m := reader t) (n := reader s) v slot before ?_ ?_
  · exact fun a _ outside => frame a outside
  · rw [data]
    exact after

theorem counted_effect {l : Layout} {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (s : Cpu) (base n : Address)
    (before : peerCount (reader s) l.lookup ≤ 16)
    (data : (reader s).word l.found.base = n) :
    let t := counted l base n s
    lookupAt (reader t) l.lookup =
      {lookupAt (reader s) l.lookup with found := n+1#64} ∧
    ∀ a, ¬l.found.Contains a → t.mem.read a = s.mem.read a := by
  intro t
  have frame : ∀ a, ¬l.found.Contains a → t.mem.read a = s.mem.read a := by
    intro a outside
    exact writeN_outside s.mem _ _ (n+1#64) 8
      (fun j hj eq => outside (eq ▸ Layout.found_byte v slot hj))
  have written : t.mem.readSize .q l.found.base = n+1#64 :=
    read_write_word s.mem l.found.base (n+1#64)
  exact ⟨counted_reader v slot s t n before data written frame,frame⟩

end Discv5.NodesRecord.X86_64
