import ImportedProofs.Discv5NodesRecord.RISCV64Routed

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode.RISCV64 (NodeSite NodeResult)
open Discv5.NodeAdd.RISCV64 (Completed)

variable {code : Region}

set_option maxHeartbeats 3000000 in
theorem Buffered.route (resume : Buffered d p base s u r 125) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (text : l.ProtectedText code)
    (frame : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      ¬LookupWrite l a → (reader p u).byte a = (reader p s).byte a)
    (ptr : (reader p s).word (l.workspace.base+8#64) = l.state)
    (aligned : Sail.BitVec.access (childPC base .addNode) 0 = 0#1)
    (site : NodeSite (l.routing d.wire code) p (sendAdd l base u) (childPC base .addNode)) :
    let b := (sendAdd l base u)
    BodyReplay base (link s) u (addTrace base) b ∧ DataSame l (reader p b) (reader p u) ∧
    let q := l.routing d.wire code
    NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    ∃ z events t, Completed (childPC base .addNode) b z events ∧ events.length ≤ OnAddNode.Target.riscv64.nodeSteps ∧
      NodeResult p b z r.record (NodeAdd.reference ((reader p s).table l.workspace.base) (OnAddNode.routed d.wire r (accepted_key resume.ok))) ∧
      BodyReplay base (link s) z (exitTrace s base) t ∧ Restored p s t ∧ t.mem = z.mem ∧
      (∀ a : Address, (∀ addr, a = p.physical addr →
        ¬q.nodeStack.Contains addr ∧ ¬q.table.Contains addr ∧ ¬q.timer.Contains addr) →
        z.mem[a.toNat]? = b.mem[a.toNat]?) := by
  intro b
  obtain ⟨path,kc⟩ := send_add (resume.toCheckpoint.ready h loan) resume.pc resume.work aligned
  have saved : Retained l p base s b := ⟨resume.retained.cells⟩
  have before := after_local resume.live kc (show b.mem = u.mem from rfl)
  have ret : NodeAdd.RISCV64.continuation b = sitePC base 133 := by
    have x1 : b.regs.get? .x1 = some (sitePC base 133) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    simp [NodeAdd.RISCV64.continuation,x1]
  have same := (table_preserved (m := reader p u) (n := reader p s) v frame ptr).2
  exact ⟨path,fun _ _ => rfl,route_exit v h loan text site resume.ok resume.resident same saved ret before⟩

end Discv5.NodesRecord.RISCV64
