import ImportedProofs.Discv5OnPong.Route

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

def Selected (i : Input) := accept i = some (sequenceOf i,indexOf i)
def Proper (i : Input) := ipLength i.query ≠ none ∧ (octets i = 4 ∨ octets i = 16)

theorem present_value {α : Type} {value : Option α} (fallback : α) (live : value ≠ none) :
    value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some v => rfl

theorem select_request (full : i.id.length = 8) (seq : number i.query 1 ≠ none)
    (hit : matched i ≠ none) : Selected i := by
  have first : number i.query 1 = some (sequenceOf i) := present_value _ seq
  have second : matched i = some (indexOf i) := present_value _ hit
  unfold Selected accept
  rw [if_neg (not_not.mpr full),first]
  simp only [bind,Option.bind,second]

theorem Selected.hit (h : Selected i) : matched i = some (indexOf i) :=
  (accepted_match h).2.2

theorem not_selected (bad : i.id.length ≠ 8 ∨ number i.query 1 = none ∨ matched i = none) :
    accept i = none := by
  cases e : accept i with
  | none => rfl
  | some pair =>
    obtain ⟨seq,j⟩ := pair
    obtain ⟨full,seqOk,hit⟩ := accepted_match e
    rcases bad with no|no|no
    · contradiction
    · rw [no] at seqOk; contradiction
    · rw [no] at hit; contradiction

theorem record_address (h : Selected i) :
    requestAddress l i = (record l (indexOf i)).base := by
  rw [requestAddress,h.hit]
  rfl

theorem Decoded.live_ip (h : Decoded m l i.query) (v : l.Valid d)
    (ok : i.query.children[2]? ≠ none) : ipRoot l i.query ≠ 0#64 := by
  cases e : i.query.children[2]? with
  | none => contradiction
  | some x => exact h.field_nonzero v (r := 2) e

theorem Decoded.ip_kind (h : Decoded m l i.query) (live : ipRoot l i.query ≠ 0#64) :
    m.read64 (ipRoot l i.query) = 1#64 ↔ ipLength i.query ≠ none := by
  obtain ⟨x,e,_,info⟩ := h.present live
  rw [info.kind]
  cases x <;> simp [ipLength,e,describe,bind,Option.bind]

theorem Decoded.ip_width (h : Decoded m l i.query) (live : ipRoot l i.query ≠ 0#64)
    (ok : ipLength i.query ≠ none) : (width m (ipRoot l i.query)).toNat = octets i := by
  obtain ⟨b,e,len,_⟩ := h.string live ((h.ip_kind live).mpr ok)
  simp [len,octets,ipLength,e,bind,Option.bind]

theorem Proper.suitable (h : Proper i) (dec : Decoded m l i.query) (v : l.Valid d) :
    Suitable l i.query m := by
  have existsIp : i.query.children[2]? ≠ none := by
    intro bad
    exact h.1 (by simp [ipLength,bad,bind,Option.bind])
  have live := dec.live_ip v existsIp
  have len := dec.ip_width live h.1
  refine ⟨live,(dec.ip_kind live).mpr h.1,?_⟩
  exact h.2.imp (fun a => BitVec.eq_of_toNat_eq (len.trans a)) (fun a => BitVec.eq_of_toNat_eq (len.trans a))

theorem Proper.locate (h : Proper i) (dec : Decoded m l i.query) (v : l.Valid d)
    (ok : number i.query 3 ≠ none) (small : (portOf i).toNat < 65536) :
    Located l i.query (seen i) m ∧ (seen i).bytes.length = octets i := by
  have place := h.suitable dec v
  have bytes := (dec.usable v place).1
  have size := dec.ip_width place.1 h.1
  have same : seen i = ⟨payload l m (ipRoot l i.query),portOf i⟩ := by rw [seen,bytes]; rfl
  rw [same]
  exact ⟨OnPong.locate dec v place (present_value 0 ok) small,
    by simp only [payload,readBytes_length,size]⟩

theorem skipped_ip (bad : ip i.query = none) (eq : Unchanged l m n) : Publication l i d m n := by
  apply Publication.skipped _ eq
  simp [publish,observation,bad,bind,Option.bind]

theorem skipped_port (bad : number i.query 3 = none ∨ ¬ (portOf i).toNat < 65536)
    (eq : Unchanged l m n) : Publication l i d m n := by
  apply Publication.skipped _ eq
  cases hit : ip i.query with
  | none => simp [publish,observation,hit,bind,Option.bind]
  | some b =>
    cases e : number i.query 3 with
    | none => simp only [publish,observation,hit,e,bind,Option.bind]
    | some port =>
      have enough := bad.resolve_left (by intro z; rw [e] at z; contradiction)
      rw [portOf,e] at enough
      change ¬ port.toNat < 65536 at enough
      simp only [publish,observation,hit,e,bind,Option.bind,if_neg enough]

theorem skipped_room (bad : ¬ 80 ≤ d.capacity - 24 - d.used)
    (eq : Unchanged l m n) : Publication l i d m n := by
  apply Publication.skipped _ eq
  have short := Action.reference_short (kind := 4) (Nat.lt_of_not_ge bad)
  cases e : observation i.query <;> simp only [publish,e,bind,Option.bind,short]

theorem peer_present (ok : found i (indexOf i) ≠ none) :
    found i (indexOf i) = some (peerOf i) := present_value _ ok

theorem refresh_if (ok : found i (indexOf i) ≠ none) :
    refresh i (sequenceOf i) (indexOf i) =
      if (i.stored (peerOf i)).toNat < (sequenceOf i).toNat then some (peerOf i) else none := by
  change (found i (indexOf i)).bind _ = _
  rw [peer_present ok]
  rfl

end Discv5.OnPong
