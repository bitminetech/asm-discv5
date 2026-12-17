import ImportedProofs.Discv5OnNodes.SlotRead
import ImportedProofs.Discv5OnNodes.ARM64NativeRoute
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

theorem copy_same {m n : Memory} {a b : Address} {len : Nat}
    (h : Copy.ARM64.readBytes m a len = Copy.ARM64.readBytes n b len)
    (k : Nat) (fit : k < len) :
    m.read8 (a+BitVec.ofNat 64 k) = n.read8 (b+BitVec.ofNat 64 k) := by
  induction len generalizing k a b with
  | zero => omega
  | succ len ih =>
    rw [Copy.ARM64.readBytes,Copy.ARM64.readBytes,List.cons.injEq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [Nat.add_comm k,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc]
      exact ih h.2 k (by omega)

theorem payload_id (h : NodeAdd.ARM64.NativePayloadProvenance b enr z.mem j) :
    (reader z).node (NodeAdd.slotAddress (NodeAdd.ARM64.view b) j) = (NodeAdd.ARM64.decodedRecord b enr).id := by
  apply NodesRecord.id_ext
  intro k fit
  change NodeAdd.idBytes ((reader z).node _) k =
    NodeAdd.idBytes ((reader b).node (NodeAdd.ARM64.enrBase b)) k
  rw [(reader z).network _ k fit,(reader b).network _ k fit]
  exact copy_same h.2.1 k fit

end Discv5.NodesRecord.ARM64
