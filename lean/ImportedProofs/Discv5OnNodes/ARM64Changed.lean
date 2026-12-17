import ImportedProofs.Discv5OnNodes.ARM64ReadSlot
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

theorem changed_install
    (out : NodeResult b z enr (.install j marker bucket ep)) :
    (reader z).slot (NodeAdd.slotAddress (NodeAdd.ARM64.view b) j) =
      ⟨(NodeAdd.ARM64.decodedRecord b enr).id,marker,bucket,BitVec.ofNat 64 enr.seq.toNat,(NodeAdd.ARM64.view b).now,ep⟩ := by
  obtain ⟨_,payload,endpoint,tag,seq,added,_⟩ := out.2.1 _ _ _ _ rfl
  simp only [Copy.ARM64.readBytes,List.cons.injEq] at tag
  rw [BitVec.add_assoc] at tag
  have id := payload_id (z := z) payload
  rw [OnAddNode.Reader.slot,id]
  have markerEq : (reader z).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+104#64) = marker := tag.1
  have bucketEq : (reader z).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+105#64) = bucket := tag.2.1
  have time : (reader z).word ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+120#64) = (NodeAdd.ARM64.view b).now := added
  have number : (reader z).word ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+112#64) = BitVec.ofNat 64 enr.seq.toNat := seq
  have epEq : (reader z).endpoint ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+72#64) = ep := endpoint
  rw [markerEq,bucketEq,time,number,epEq]

theorem changed_refresh (out : NodeResult b z enr (.refresh j ep)) :
    (reader z).slot (NodeAdd.slotAddress (NodeAdd.ARM64.view b) j) =
      { (NodeAdd.ARM64.view b).slots j with id := (NodeAdd.ARM64.decodedRecord b enr).id, endpoint := ep, sequence := BitVec.ofNat 64 enr.seq.toNat } := by
  obtain ⟨_,payload,endpoint,seq,_,prior⟩ := out.2.2.1 _ _ rfl
  have tag := prior 104 2 (.inr (.inl (by decide)))
  simp only [Copy.ARM64.readBytes,List.cons.injEq] at tag
  simp only [BitVec.add_assoc] at tag
  have saved := prior 120 8 (.inr (.inr (.inl (by decide))))
  have time : (reader z).word ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+120#64) = (reader b).word ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+120#64) := by
    apply OnAddNode.Reader.Same.word
    exact copy_same saved
  have id := payload_id (z := z) payload
  have markerEq : (reader z).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+104#64) = (reader b).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+104#64) := tag.1
  have bucketEq : (reader z).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+105#64) = (reader b).byte ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+105#64) := tag.2.1
  have number : (reader z).word ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+112#64) = BitVec.ofNat 64 enr.seq.toNat := seq
  have epEq : (reader z).endpoint ((NodeAdd.slotAddress (NodeAdd.ARM64.view b) j)+72#64) = ep := endpoint
  rw [OnAddNode.Reader.slot,id,markerEq,bucketEq,time,number,epEq]
  rfl

end Discv5.NodesRecord.ARM64
