import ImportedProofs.Discv5OnHandshake.HandshakeData
import Proofs.Discv5OnAddNodeStable

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1200000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

open ENRDecode (CheckedRecord)

/-- A cached public key occupies the 33 bytes immediately after the node ID. -/
def PeerKeys (l : Layout) (i : Input) (m : Memory) :=
  ∀ k < 442, octets m (staticKey l (.cached k)) 33 = (i.peerKey k).toList

theorem PeerKeys.transfer (old : PeerKeys l i m) (v : l.Valid d) (nodes : SameBytes m n (nodeTable l)) :
    PeerKeys l i n := by
  intro k hk
  have key := (nodes.inside (node_window v hk).1).slice (off := 32) (len := 33)
    (by change 32+33 ≤ 448; decide)
  exact (kept_octets key.1 key.2).trans (old k hk)

theorem PeerKeys.scan (old : PeerKeys l i m) (v : l.Valid d) (step : ScanFrame l m n) :
    PeerKeys l i n :=
  old.transfer v ((tables_unchanged v step).slice (off := 2096) (len := 442*448)
    (by change 2096+442*448 ≤ 228784; decide))

/-- A supplied record must be the very record admitted by the decoder,
    including its raw signed bytes and the key published for comparison. -/
def Evidence (l : Layout) (i : Input) (m : Memory) : Source → Prop
  | .cached k => i.record.size = 0 ∧ lookup i = some k
  | .supplied row => ∃ (r : CheckedRecord) (size : r.publicKey.size = 33),
      row = OnAddNode.routed i.record r size ∧
      ENRDecode.reference 10240 i.record = .checked r ∧ r.nodeId = i.sender ∧
      OnAddNode.Published (field m (publication l).base) r

theorem Evidence.resolve_peer (h : Evidence l i m src) (dec : Decoded i) :
    resolve i = some src := by
  cases src with
  | cached k =>
    obtain ⟨empty,found⟩ := h
    rw [absent empty,found]; rfl
  | supplied row =>
    obtain ⟨r,size,rfl,good,id,_⟩ := h
    exact (checked dec good ((compared r i).mpr id)).choose_spec.1

theorem Evidence.transfer (h : Evidence l i m src) (same : SameBytes m n (publication l)) :
    Evidence l i n src := by
  cases src with
  | cached k => exact h
  | supplied row =>
    obtain ⟨r,size,eq,good,id,pub⟩ := h
    exact ⟨r,size,eq,good,id,pub.preserve size (fun k hk =>
      same.octet k (by change k < 3208; omega))⟩

theorem Evidence.opened (h : Evidence l i m src) (v : l.Valid d) (step : OpenKeep l m n) :
    Evidence l i n src := by
  have area := (record_areas v 0 (by decide)).output
  have sep : (publication l).Disjoint l.plaintext :=
    offsets_apart v.scratch.1 (by decide) (by have := v.room; omega) (by decide) (by decide)
  exact h.transfer ⟨area.1,fun a x => step _ (.inl (.inl (area.2 a x))) (fun y => sep a ⟨x,y⟩)⟩

theorem Evidence.workspace (h : Evidence l i m src) (v : l.Valid d) (step : SameBytes m n l.scratch) :
    Evidence l i n src :=
  h.transfer (step.inside (record_areas v 0 (by decide)).output)

theorem Evidence.verifier (h : Evidence l i m src) (keys : PeerKeys l i m)
    (data : HandshakeData l i j off m) : VerifyData l i j src m := by
  apply data.verifier
  cases src with
  | cached k => exact keys k (table_bound h.2)
  | supplied row =>
    obtain ⟨r,size,rfl,_,_,pub⟩ := h
    exact supplied_key size pub

theorem evidence_of_compared {r : CheckedRecord} (dec : Decoded i)
    (good : ENRDecode.reference 10240 i.record = .checked r)
    (pub : OnAddNode.Published (field m (publication l).base) r)
    (matchId : identityBit i r ≠ 0) :
    ∃ size, Evidence l i m (.supplied (OnAddNode.routed i.record r size)) := by
  have id := of_not_not (mt identity_zero.mpr matchId)
  have size := (OnAddNode.authentication (OnAddNode.selection.mp (selected_record dec good)).2.2).keySize
  exact ⟨size,r,size,rfl,good,id,pub⟩

end Discv5.OnHandshake
