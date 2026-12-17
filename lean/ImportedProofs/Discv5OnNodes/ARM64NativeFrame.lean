import ImportedProofs.Discv5OnNodes.Untouched
import ImportedProofs.Discv5OnNodes.ARM64Changed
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

open OnNodes (nativeSlot timer timer_apart timer_header Untouched)
theorem native_frame {choice : NodeAdd.Decision}
    (v : l.Valid) (state : NodeAdd.ARM64.stateBase b = l.state)
    (out : NodeResult b z enr choice) :
    Untouched l (reader z) (reader b) choice := by
  have table : NodeAdd.ARM64.tableLoan b = l.table := by
    change (⟨NodeAdd.ARM64.stateBase b+2096#64,442*448⟩ : Region) = _
    rw [state]
    rfl
  have addr (k : Nat) : (⟨NodeAdd.slotAddress (NodeAdd.ARM64.view b) k,448⟩ : Region) =
      nativeSlot l k := by
    change (⟨Reference.NodeCount.slotAddress (NodeAdd.ARM64.stateBase b+2096#64) k,448⟩ : Region) = _
    rw [state]
    rfl
  have header : NodeAdd.ARM64.stateHeader b = l.header := by
    change (⟨NodeAdd.ARM64.stateBase b,2096⟩ : Region) = _
    rw [state]
    rfl
  constructor
  · intro idle a hit
    obtain ⟨fixed,rest,_⟩ := out.2.2.2.2.2 idle
    apply Crypto.ARM64.Imported.read8_of_cell
    exact hit.elim (fun h => rest a (table.symm ▸ h))
      (fun h => fixed a (header.symm ▸ timer_header v h))
  · intro k tag band endpoint eq a hit free
    apply Crypto.ARM64.Imported.read8_of_cell
    exact (out.2.2.2.1 k tag band endpoint eq).2 a (table.symm ▸ hit) (by rw [addr];exact free)
  · intro k endpoint eq a hit free
    apply Crypto.ARM64.Imported.read8_of_cell
    exact (out.2.2.2.2.1 k endpoint eq).2 a (table.symm ▸ hit) (by rw [addr];exact free)

end Discv5.NodesRecord.ARM64
