import ImportedProofs.Discv5OnNodes.ARM64NativeFrame
namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s images} {f : Entry l t images} {w : State}

open Discv5.OnAddNode.ARM64 (record_at decoded)

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.ARM64 (NodeResult)

open OnNodes (Updates FrameEq read_slot lanes word_same)
open NodeAdd (refreshTime)

variable {b z : State} {j : Nat} {enr : EthLib.Networking.Enr.Enr}
  {marker bucket : BitVec 8} {ep : ENREndpoint.Endpoint}

open OnNodes (InTable decision_bounded same_revise)

theorem before_update (state : NodeAdd.ARM64.stateBase b = l.state) :
    Updates l (reader b) (NodeAdd.ARM64.view b) := by
  constructor
  · rw [← state]
    rfl
  · intro k _
    rw [← state]
    rfl

theorem native_updates {choice : NodeAdd.Decision}
    (v : l.Valid) (state : NodeAdd.ARM64.stateBase b = l.state)
    (bound : InTable choice) (out : NodeResult b z enr choice) :
    Updates l (reader z) (revise (NodeAdd.ARM64.view b) (NodeAdd.ARM64.decodedRecord b enr) choice) := by
  have pre := before_update state
  have keep := native_frame v state out
  have addr (k : Nat) : Reference.NodeCount.slotAddress (l.state+2096#64) k =
      NodeAdd.slotAddress (NodeAdd.ARM64.view b) k := by
    rw [← state]
    rfl
  cases choice with
  | «omit» => exact keep.idle_effect v pre (.inl rfl)
  | retain j => exact keep.idle_effect v pre (.inr ⟨j,rfl⟩)
  | install j marker bucket ep =>
    constructor
    · rw [← state]
      exact (out.2.2.2.1 j marker bucket ep rfl).1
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
      exact (out.2.2.2.2.1 j ep rfl).1
    intro k fit
    by_cases hit : k = j
    · subst k
      simp only [revise,if_true,addr]
      exact changed_refresh out
    · simp only [revise,if_neg hit]
      exact (keep.refresh _ _ rfl).other v pre fit bound hit

theorem memory_reader (mem : u.mem = z.mem) : (reader u) = (reader z) := by
  cases u
  cases z
  cases mem
  rfl

theorem NativeRoute.applied (call : NativeRoute e u)
    (keep : FrameEq l (reader u) (reader s)) : Applied e u := by
  obtain ⟨desc,record,b,z,events,fields,_,_,mem,result⟩ := call
  have bound : InTable (expected e).routing := decision_bounded _ _
  have writes := native_updates e.valid fields.stateAt bound result
  have bytes := (record_at fields.raw (OnAddNode.valid_length fields.selected).2).2.2.2
  have value := decoded fields.published (accepted_key fields.selected) bytes
  rw [value] at writes
  rw [← memory_reader mem] at writes
  exact Updates.applied keep e.valid e.init fields.table fields.selected writes

theorem Run.applied {history : History l} (run : Run e history u)
    (keep : FrameEq l (reader u) (reader s)) : Applied e u :=
  run.table_cases.elim id (fun call => call.applied keep)

end Discv5.NodesRecord.ARM64
