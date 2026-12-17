import ImportedProofs.Discv5OnNodes.RISCV64ReadSlot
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

theorem changed_install
    (out : NodeResult p b z enr (.install j marker bucket ep)) :
    (reader p z).slot (NodeAdd.slotAddress (NodeAdd.RISCV64.tableView p b) j) =
      ⟨(NodeAdd.RISCV64.decodedRecord p b enr).id,marker,bucket,BitVec.ofNat 64 enr.seq.toNat,(NodeAdd.RISCV64.tableView p b).now,ep⟩ := by
  exact read_install (out.2.1 _ _ _ _ rfl).1

theorem changed_refresh (out : NodeResult p b z enr (.refresh j ep)) :
    (reader p z).slot (NodeAdd.slotAddress (NodeAdd.RISCV64.tableView p b) j) =
      { (NodeAdd.RISCV64.tableView p b).slots j with id := (NodeAdd.RISCV64.decodedRecord p b enr).id, endpoint := ep, sequence := BitVec.ofNat 64 enr.seq.toNat } := by
  exact read_refresh (out.2.2.1 _ _ rfl).1

end Discv5.NodesRecord.RISCV64
