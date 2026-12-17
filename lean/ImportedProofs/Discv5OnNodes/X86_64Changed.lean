import ImportedProofs.Discv5OnNodes.X86_64ReadSlot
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

theorem changed_install
    (out : NodeResult b z enr (.install j marker bucket ep)) :
    (reader z).slot (NodeAdd.slotAddress (NodeAdd.X86_64.view b) j) =
      ⟨(NodeAdd.X86_64.decodedRecord b enr).id,marker,bucket,BitVec.ofNat 64 enr.seq.toNat,(NodeAdd.X86_64.view b).now,ep⟩ := by
  exact read_install (out.2.1 _ _ _ _ rfl).2.1

theorem changed_refresh (out : NodeResult b z enr (.refresh j ep)) :
    (reader z).slot (NodeAdd.slotAddress (NodeAdd.X86_64.view b) j) =
      { (NodeAdd.X86_64.view b).slots j with id := (NodeAdd.X86_64.decodedRecord b enr).id, endpoint := ep, sequence := BitVec.ofNat 64 enr.seq.toNat } := by
  exact read_refresh (out.2.2.1 _ _ rfl).2.1

end Discv5.NodesRecord.X86_64
