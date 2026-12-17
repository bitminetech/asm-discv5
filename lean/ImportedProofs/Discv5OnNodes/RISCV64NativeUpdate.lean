import ImportedProofs.Discv5OnNodes.RISCV64NativeFrame
namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

open Discv5.OnAddNode.RISCV64 (record_at decoded)

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.RISCV64 (NodeResult)

open OnNodes (Updates FrameEq read_slot lanes word_same)
open NodeAdd (refreshTime)

variable {b z : Machine} {j : Nat} {enr : EthLib.Networking.Enr.Enr}
  {marker bucket : BitVec 8} {ep : ENREndpoint.Endpoint}

open OnNodes (InTable decision_bounded same_revise)

theorem before_update (state : NodeAdd.RISCV64.stateBase p b = l.state) :
    Updates l (reader p b) (NodeAdd.RISCV64.tableView p b) := by
  constructor
  · rw [← state]
    rfl
  · intro k _
    rw [← state]
    rfl

theorem native_updates {choice : NodeAdd.Decision} {start : Address}
    (v : l.Valid) (state : NodeAdd.RISCV64.stateBase p b = l.state)
    (entry : NodeAdd.RISCV64.Entry p b start enr)
    (bound : InTable choice) (out : NodeResult p b z enr choice) :
    Updates l (reader p z) (revise (NodeAdd.RISCV64.tableView p b) (NodeAdd.RISCV64.decodedRecord p b enr) choice) := by
  have pre := before_update state
  have keep := native_frame v state entry bound out
  have addr (k : Nat) : Reference.NodeCount.slotAddress (l.state+2096#64) k =
      NodeAdd.slotAddress (NodeAdd.RISCV64.tableView p b) k := by
    rw [← state]
    rfl
  cases choice with
  | «omit» => exact keep.idle_effect v pre (.inl rfl)
  | retain j => exact keep.idle_effect v pre (.inr ⟨j,rfl⟩)
  | install j marker bucket ep =>
    constructor
    · rw [← state]
      exact (out.2.1 j marker bucket ep rfl).2.1
    intro k fit
    by_cases hit : k = j
    · subst k
      simp only [revise,if_true,addr]
      exact changed_install out
    · simp only [revise,if_neg hit]
      exact (keep.install _ _ _ _ rfl).other v pre fit bound hit
  | refresh j ep =>
    constructor
    · rw [← state]
      exact (out.2.2.1 j ep rfl).2.1
    intro k fit
    by_cases hit : k = j
    · subst k
      simp only [revise,if_true,addr]
      exact changed_refresh out
    · simp only [revise,if_neg hit]
      exact (keep.refresh _ _ rfl).other v pre fit bound hit

theorem memory_reader (mem : u.mem = z.mem) : (reader p u) = (reader p z) := by
  cases u
  cases z
  cases mem
  rfl

theorem NativeRoute.applied (call : NativeRoute e u)
    (keep : FrameEq l (reader p u) (reader p s)) : Applied e u := by
  obtain ⟨desc,record,b,z,events,fields,entry,_,mem,result⟩ := call
  have bound : InTable (expected e).routing := decision_bounded _ _
  have writes := native_updates e.valid fields.stateAt entry bound result
  have bytes := (record_at fields.raw (OnAddNode.valid_length fields.selected).2).2.2.2
  have value := decoded fields.published (accepted_key fields.selected) bytes
  rw [value] at writes
  rw [← memory_reader (p := p) mem] at writes
  exact Updates.applied keep e.valid e.init fields.table fields.selected writes

theorem Run.applied {history : History l} (run : Run e history u)
    (keep : FrameEq l (reader p u) (reader p s)) : Applied e u :=
  run.table_cases.elim id (fun call => call.applied keep)

end Discv5.NodesRecord.RISCV64
