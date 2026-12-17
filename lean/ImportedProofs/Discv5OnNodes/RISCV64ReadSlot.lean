import ImportedProofs.Discv5OnNodes.SlotRead
import ImportedProofs.Discv5OnNodes.RISCV64NativeRoute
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

theorem read_install {addr : Address}
    (h : ∀ k < 448, NodeAdd.RISCV64.slotByte p z addr k = NodeAdd.installSlot (NodeAdd.RISCV64.tableView p b) (NodeAdd.RISCV64.decodedRecord p b enr) marker bucket ep k) :
    (reader p z).slot addr =
      ⟨(NodeAdd.RISCV64.decodedRecord p b enr).id,marker,bucket,
        BitVec.ofNat 64 enr.seq.toNat,(NodeAdd.RISCV64.tableView p b).now,ep⟩ := by
  have id : ∀ k < 32, (reader p z).byte (addr+BitVec.ofNat 64 k) = NodeAdd.idBytes (NodeAdd.RISCV64.decodedRecord p b enr).id k := by
    intro k fit
    have eq := congrArg UInt8.toBitVec (h k (by omega))
    rw [NodeAdd.installSlot,NodeAdd.setPayload,if_pos fit] at eq
    exact eq
  have mark : (reader p z).byte (addr+104#64) = marker := by
    change (view p z).byteAt (addr+BitVec.ofNat 64 (104)) = _
    have eq := congrArg UInt8.toBitVec (h (104) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (104)) = _ from eq]
    rfl
  have group : (reader p z).byte (addr+105#64) = bucket := by
    change (view p z).byteAt (addr+BitVec.ofNat 64 (105)) = _
    have eq := congrArg UInt8.toBitVec (h (105) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (105)) = _ from eq]
    rfl
  have added : (reader p z).word (addr+120#64) = (NodeAdd.RISCV64.tableView p b).now := by
    apply lanes.read (off := 120)
    intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (120+k)) = _
    have eq := congrArg UInt8.toBitVec (h (120+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (120+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 120+k-120 = k by omega]
    rfl
  rw [read_slot (NodeAdd.RISCV64.decodedRecord p b enr) ep id,mark,group,added]
  · rfl
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (112+k)) = _
    have eq := congrArg UInt8.toBitVec (h (112+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (112+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 112+k-112 = k by omega]
    rfl
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (72+k)) = _
    have eq := congrArg UInt8.toBitVec (h (72+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (72+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_pos (by omega)]
    rw [show (72+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (80+k)) = _
    have eq := congrArg UInt8.toBitVec (h (80+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (80+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_pos (by omega)]
    rw [show (80+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (88+k)) = _
    have eq := congrArg UInt8.toBitVec (h (88+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (88+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show (88+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (96+k)) = _
    have eq := congrArg UInt8.toBitVec (h (96+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (96+k)) = _ from eq]
    rw [NodeAdd.installSlot,NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [show (96+k-72)%8 = k by omega]

theorem read_refresh {addr : Address}
    (h : ∀ k < 448, NodeAdd.RISCV64.slotByte p z addr k = NodeAdd.setPayload (NodeAdd.RISCV64.decodedRecord p b enr) ep (NodeAdd.RISCV64.slotByte p b addr) k) :
    (reader p z).slot addr =
      ⟨(NodeAdd.RISCV64.decodedRecord p b enr).id,(reader p b).byte (addr+104#64),(reader p b).byte (addr+105#64),
        BitVec.ofNat 64 enr.seq.toNat,(reader p b).word (addr+120#64),ep⟩ := by
  have id : ∀ k < 32, (reader p z).byte (addr+BitVec.ofNat 64 k) = NodeAdd.idBytes (NodeAdd.RISCV64.decodedRecord p b enr).id k := by
    intro k fit
    have eq := congrArg UInt8.toBitVec (h k (by omega))
    rw [NodeAdd.setPayload,if_pos fit] at eq
    exact eq
  have mark : (reader p z).byte (addr+104#64) = (reader p b).byte (addr+104#64) := by
    change (view p z).byteAt (addr+BitVec.ofNat 64 (104)) = _
    have eq := congrArg UInt8.toBitVec (h (104) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (104)) = _ from eq]
    rfl
  have group : (reader p z).byte (addr+105#64) = (reader p b).byte (addr+105#64) := by
    change (view p z).byteAt (addr+BitVec.ofNat 64 (105)) = _
    have eq := congrArg UInt8.toBitVec (h (105) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (105)) = _ from eq]
    rfl
  have added : (reader p z).word (addr+120#64) = (reader p b).word (addr+120#64) := by
    apply word_same (off := 120)
    intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (120+k)) = _
    have eq := congrArg UInt8.toBitVec (h (120+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (120+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  rw [read_slot (NodeAdd.RISCV64.decodedRecord p b enr) ep id,mark,group,added]
  · rfl
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (112+k)) = _
    have eq := congrArg UInt8.toBitVec (h (112+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (112+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 112+k-112 = k by omega]
    rfl
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (72+k)) = _
    have eq := congrArg UInt8.toBitVec (h (72+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (72+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_pos (by omega)]
    rw [show (72+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (80+k)) = _
    have eq := congrArg UInt8.toBitVec (h (80+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (80+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_pos (by omega)]
    rw [show (80+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (88+k)) = _
    have eq := congrArg UInt8.toBitVec (h (88+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (88+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show (88+k-72)%8 = k by omega]
  · intro k fit
    change (view p z).byteAt (addr+BitVec.ofNat 64 (96+k)) = _
    have eq := congrArg UInt8.toBitVec (h (96+k) (by omega))
    rw [show (view p z).byteAt (addr+BitVec.ofNat 64 (96+k)) = _ from eq]
    rw [NodeAdd.setPayload,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.endpointByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [show (96+k-72)%8 = k by omega]

end Discv5.NodesRecord.RISCV64
