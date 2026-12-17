import ImportedProofs.Discv5OnNodes.SlotRead
import ImportedProofs.Discv5OnNodes.X86_64NativeRoute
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

theorem read_install {addr : Address}
    (h : ∀ k < 448, z.mem.read (addr+BitVec.ofNat 64 k) = NodeAdd.X86_64.installedByte b enr (NodeAdd.X86_64.endpointByte ep) marker bucket k) :
    (reader z).slot addr =
      ⟨(NodeAdd.X86_64.decodedRecord b enr).id,marker,bucket,
        BitVec.ofNat 64 enr.seq.toNat,(NodeAdd.X86_64.view b).now,ep⟩ := by
  have id : ∀ k < 32, (reader z).byte (addr+BitVec.ofNat 64 k) = NodeAdd.idBytes (NodeAdd.X86_64.decodedRecord b enr).id k := by
    intro k fit
    change z.mem.read _ = NodeAdd.idBytes ((reader b).node (NodeAdd.X86_64.enrBase b)) k
    rw [(reader b).network _ k fit,h k (by omega)]
    rw [NodeAdd.X86_64.installedByte,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rfl
  have mark : (reader z).byte (addr+104#64) = marker := by
    change z.mem.read (addr+BitVec.ofNat 64 (104)) = _
    rw [h (104) (by omega)]
    rfl
  have group : (reader z).byte (addr+105#64) = bucket := by
    change z.mem.read (addr+BitVec.ofNat 64 (105)) = _
    rw [h (105) (by omega)]
    rfl
  have added : (reader z).word (addr+120#64) = (NodeAdd.X86_64.view b).now := by
    apply lanes.read (off := 120)
    intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (120+k)) = _
    rw [h (120+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 120+k-120 = k by omega]
    rfl
  rw [read_slot (NodeAdd.X86_64.decodedRecord b enr) ep id,mark,group,added]
  · rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (112+k)) = _
    rw [h (112+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 112+k-112 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (72+k)) = _
    rw [h (72+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_pos (by omega)]
    rw [show 72+k-72 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (80+k)) = _
    rw [h (80+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_pos (by omega)]
    rw [show 80+k-72-8 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (88+k)) = _
    rw [h (88+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 88+k-72-16 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (96+k)) = _
    rw [h (96+k) (by omega)]
    rw [NodeAdd.X86_64.installedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [show 96+k-72-24 = k by omega]
    rfl

theorem read_refresh {addr : Address}
    (h : ∀ k < 448, z.mem.read (addr+BitVec.ofNat 64 k) = NodeAdd.X86_64.refreshedByte b enr ep addr k) :
    (reader z).slot addr =
      ⟨(NodeAdd.X86_64.decodedRecord b enr).id,(reader b).byte (addr+104#64),(reader b).byte (addr+105#64),
        BitVec.ofNat 64 enr.seq.toNat,(reader b).word (addr+120#64),ep⟩ := by
  have id : ∀ k < 32, (reader z).byte (addr+BitVec.ofNat 64 k) = NodeAdd.idBytes (NodeAdd.X86_64.decodedRecord b enr).id k := by
    intro k fit
    change z.mem.read _ = NodeAdd.idBytes ((reader b).node (NodeAdd.X86_64.enrBase b)) k
    rw [(reader b).network _ k fit,h k (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rfl
  have mark : (reader z).byte (addr+104#64) = (reader b).byte (addr+104#64) := by
    change z.mem.read (addr+BitVec.ofNat 64 (104)) = _
    rw [h (104) (by omega)]
    rfl
  have group : (reader z).byte (addr+105#64) = (reader b).byte (addr+105#64) := by
    change z.mem.read (addr+BitVec.ofNat 64 (105)) = _
    rw [h (105) (by omega)]
    rfl
  have added : (reader z).word (addr+120#64) = (reader b).word (addr+120#64) := by
    apply word_same (off := 120)
    intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (120+k)) = _
    rw [h (120+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  rw [read_slot (NodeAdd.X86_64.decodedRecord b enr) ep id,mark,group,added]
  · rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (112+k)) = _
    rw [h (112+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 112+k-112 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (72+k)) = _
    rw [h (72+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_pos (by omega)]
    rw [show 72+k-72 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (80+k)) = _
    rw [h (80+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_pos (by omega)]
    rw [show 80+k-72-8 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (88+k)) = _
    rw [h (88+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rw [show 88+k-72-16 = k by omega]
    rfl
  · intro k fit
    change z.mem.read (addr+BitVec.ofNat 64 (96+k)) = _
    rw [h (96+k) (by omega)]
    rw [NodeAdd.X86_64.refreshedByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      NodeAdd.X86_64.endpointByte,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [show 96+k-72-24 = k by omega]
    rfl

end Discv5.NodesRecord.X86_64
