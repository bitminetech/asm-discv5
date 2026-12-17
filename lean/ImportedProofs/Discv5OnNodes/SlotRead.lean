import ImportedProofs.Discv5OnNodes.Updates

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader word64)
open Discv5.Baseline

variable {m n : Reader} {p : Address}

def lanes (m : Reader) (p : Address) (off : Nat) (w : Address) :=
  ∀ k < 8, m.byte (p + BitVec.ofNat 64 (off+k)) = w.extractLsb' (8*k) 8

theorem lanes.read {off : Nat} {w : Address} (h : lanes m p off w) :
    m.word (p+BitVec.ofNat 64 off) = w := by
  have lane (k : Nat) (fit : k < 8) :
      m.byte (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (0+k)) = w.extractLsb' (8*k) 8 := by
    rw [Nat.zero_add,BitVec.add_assoc,← BitVec.ofNat_add,h k fit]
  rw [m.little]
  dsimp only [word64]
  rw [lane 7 (by decide), lane 6 (by decide), lane 5 (by decide), lane 4 (by decide),
    lane 3 (by decide), lane 2 (by decide), lane 1 (by decide), lane 0 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8),
    BitVec.extractLsb'_eq_self]

theorem word_same {off : Nat}
    (h : ∀ k < 8, m.byte (p+BitVec.ofNat 64 (off+k)) = n.byte (p+BitVec.ofNat 64 (off+k))) :
    m.word (p+BitVec.ofNat 64 off) = n.word (p+BitVec.ofNat 64 off) := by
  apply Reader.Same.word
  intro i fit
  rw [BitVec.add_assoc,← BitVec.ofNat_add,h i fit]

theorem endpoint_read (ep : ENREndpoint.Endpoint)
    (port : lanes m p 72 ep.port) (family : lanes m p 80 ep.family)
    (lo : lanes m p 88 ep.low) (hi : lanes m p 96 ep.high) :
    m.endpoint (p+72#64) = ep := by
  have shift (k : Nat) : p + 72#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (72+k) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
  unfold Reader.endpoint
  rw [show p+72#64+8#64 = p+80#64 from shift 8,
    show p+72#64+16#64 = p+88#64 from shift 16,
    show p+72#64+24#64 = p+96#64 from shift 24]
  rw [show m.word (p+72#64) = ep.port from port.read,
    show m.word (p+80#64) = ep.family from family.read,
    show m.word (p+88#64) = ep.low from lo.read,
    show m.word (p+96#64) = ep.high from hi.read]

theorem read_slot (r : NodeAdd.CheckedRecord) (ep : ENREndpoint.Endpoint)
    (id : ∀ k < 32, m.byte (p+BitVec.ofNat 64 k) = NodeAdd.idBytes r.id k)
    (seq : lanes m p 112 (BitVec.ofNat 64 r.enr.seq.toNat))
    (port : lanes m p 72 ep.port) (family : lanes m p 80 ep.family)
    (lo : lanes m p 88 ep.low) (hi : lanes m p 96 ep.high) :
    m.slot p = ⟨r.id,m.byte (p+104#64),m.byte (p+105#64),BitVec.ofNat 64 r.enr.seq.toNat,
      m.word (p+120#64),ep⟩ := by
  have node : m.node p = r.id :=
    NodesRecord.id_ext fun k fit => (m.network _ k fit).trans (id k fit)
  rw [Reader.slot,node,endpoint_read ep port family lo hi,
    show m.word (p+112#64) = BitVec.ofNat 64 r.enr.seq.toNat from seq.read]

end Discv5.OnNodes
