import ImportedProofs.Discv5OnNodes.X86_64NativeFrame
namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

open Discv5.OnAddNode.X86_64 (record_at decoded)

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.X86_64 (NodeResult)

open OnNodes (Updates FrameEq read_slot lanes word_same)
open NodeAdd (refreshTime)

variable {b z : Cpu} {j : Nat} {enr : EthLib.Networking.Enr.Enr}
  {marker bucket : BitVec 8} {ep : ENREndpoint.Endpoint}

open OnNodes (InTable decision_bounded same_revise)

theorem before_update (state : NodeAdd.X86_64.stateBase b = l.state) :
    Updates l (reader b) (NodeAdd.X86_64.view b) := by
  constructor
  · rw [← state]
    rfl
  · intro k _
    rw [← state]
    rfl

theorem native_updates {choice : NodeAdd.Decision} {g : Grants}
    (v : l.Valid) (state : NodeAdd.X86_64.stateBase b = l.state)
    (entry : NodeAdd.X86_64.Entry g b enr)
    (bound : InTable choice) (out : NodeResult b z enr choice) :
    Updates l (reader z) (revise (NodeAdd.X86_64.view b) (NodeAdd.X86_64.decodedRecord b enr) choice) := by
  have pre := before_update state
  have keep := native_frame v state entry out
  have addr (k : Nat) : Reference.NodeCount.slotAddress (l.state+2096#64) k =
      NodeAdd.slotAddress (NodeAdd.X86_64.view b) k := by
    rw [← state]
    rfl
  cases choice with
  | «omit» => exact keep.idle_effect v pre (.inl rfl)
  | retain j => exact keep.idle_effect v pre (.inr ⟨j,rfl⟩)
  | install j marker bucket ep =>
    constructor
    · rw [← state]
      exact (out.2.1 j marker bucket ep rfl).2.2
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
      exact (out.2.2.1 j ep rfl).2.2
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
  obtain ⟨desc,grant,record,b,z,events,fields,entry,_,mem,result⟩ := call
  have bound : InTable (expected e).routing := decision_bounded _ _
  have writes := native_updates e.valid fields.stateAt entry bound result
  have bytes := (record_at fields.raw (OnAddNode.valid_length fields.selected).2).2.2.2
  have value := decoded fields.published (accepted_key fields.selected) bytes
  rw [value] at writes
  rw [← memory_reader mem] at writes
  exact Updates.applied keep e.valid e.init fields.table fields.selected writes

theorem Run.applied {history : History l} (run : Run e history u)
    (keep : FrameEq l (reader u) (reader s)) : Applied e u :=
  run.table_cases.elim id (fun call => call.applied keep)

end Discv5.NodesRecord.X86_64
