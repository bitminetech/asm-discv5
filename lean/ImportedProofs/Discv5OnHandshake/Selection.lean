import ImportedProofs.Discv5OnHandshake.Store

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

open OnMessagePacket (choice challengeSlot)
open ENRDecode (CheckedRecord)

/-- At entry all 32 challenge cells have a concrete interpretation.
    No success, lookup result or selected index is required. -/
structure Ingress (l : Layout) (d : SendMessage.Input) (i : Input) (off : Nat) (m : Memory) : Prop where
  scan : ChallengeView l i m
  storage : ∀ k < 32, HandshakeData l i k off m
  peers : PeerKeys l i m
  search : Searchable l i m
  ready : Reply.Before m l d

structure Matched (l : Layout) (d : SendMessage.Input) (i : Input) (j off : Nat)
    (m : Memory) : Prop where
  found : (probe i).selected = some j
  data : HandshakeData l i j off m
  peers : PeerKeys l i m
  ready : Reply.Before m l d

theorem Matched.advance (h : Matched l d i j off m) (v : l.Valid d) (dec : Decoded i)
    (reply : l.origin = .reply) (frame : BeforeOpen l m n) : Matched l d i j off n :=
  ⟨h.found,h.data.advance v dec (matching h.found).1 frame,
    h.peers.transfer v (frame.state.inside (node_area v)),frame.reply v reply h.ready⟩

theorem Ingress.hit (start : Ingress l d i off m) (v : l.Valid d) (dec : Decoded i)
    (reply : l.origin = .reply) (frame : ScanFrame l m n) (hit : choice l (probe i) ≠ 0) :
    ∃ k, choice l (probe i) = (challengeSlot l k).base ∧ k < 32 ∧
      Matched l d i k off n ∧ Searchable l i n := by
  cases eq : (probe i).selected with
  | none => exact (hit ((challenge_zero v).mpr eq)).elim
  | some k =>
    have bound := (matching eq).1
    exact ⟨k,by simp [choice,eq],bound,⟨eq,(start.storage k bound).after_probe v dec bound frame,
      start.peers.scan v frame,(ReplyKeep.scan v frame).before v reply start.ready⟩,
      start.search.after_probe v frame⟩

theorem probe_miss (v : l.Valid d) (miss : choice l (probe i) = 0) :
    reference i = .missing := by
  simp only [reference,(challenge_zero v).mp miss]

theorem Matched.empty (h : Matched l d i j off m) (dec : Decoded i) :
    m.read64 (l.scratch.base+352) = 0 ↔ i.record.size = 0 := by
  rw [h.data.record.length]
  have limit : i.record.size < 2^64 := Nat.lt_of_le_of_lt dec.record_size.2 (by decide)
  constructor
  · intro zero
    have eq := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit] at eq
    exact eq
  · intro zero
    rw [zero]; rfl

theorem Matched.unknown (h : Matched l d i j off m) (none : resolve i = none) :
    reference i = .unknown j := by
  simp only [reference,h.found,none]

theorem Matched.cached (h : Matched l d i j off m) (empty : i.record.size = 0)
    (found : located l i ≠ 0) :
    ∃ k, located l i = member l k ∧ k < 442 ∧ Selected l d i j off (.cached k) m := by
  cases eq : lookup i with
  | none => exact (found (by simp [located,eq])).elim
  | some k => exact ⟨k,by simp [located,eq],table_bound eq,
      h.found,h.data,⟨empty,eq⟩,h.peers,h.ready⟩

theorem Matched.no_peer (h : Matched l d i j off m) (v : l.Valid d)
    (empty : i.record.size = 0) (miss : located l i = 0) : reference i = .unknown j := by
  apply h.unknown
  rw [absent empty,(located_zero v).mp miss]; rfl

theorem Matched.decode_error (h : Matched l d i j off m) (dec : Decoded i)
    (present : i.record.size ≠ 0) (result : RecordResult l i code n)
    (bad : code ≠ 0) : reference i = .unknown j :=
  h.unknown (result.failed bad present dec)

theorem Matched.decoded (h : Matched l d i j off m) (dec : Decoded i)
    (result : RecordResult l i code m) (ok : code = 0) :
    ∃ r, ENRDecode.reference 10240 i.record = .checked r ∧
      OnAddNode.Published (field m (publication l).base) r ∧ IdPair l i r m := by
  obtain ⟨r,good,pub⟩ := result.checked ok dec
  exact ⟨r,good,pub,IdPair.published pub h.data.cache⟩

theorem Matched.mismatch {r : CheckedRecord} (h : Matched l d i j off m) (dec : Decoded i)
    (good : ENRDecode.reference 10240 i.record = .checked r) (bad : identityBit i r = 0) :
    reference i = .unknown j := by
  apply h.unknown
  exact OnHandshake.mismatch dec good (mt (compared r i).mp (identity_zero.mp bad))

theorem Matched.supplied {r : CheckedRecord} (h : Matched l d i j off m) (dec : Decoded i)
    (good : ENRDecode.reference 10240 i.record = .checked r)
    (pub : OnAddNode.Published (field m (publication l).base) r)
    (same : identityBit i r ≠ 0) :
    ∃ size, Selected l d i j off (.supplied (OnAddNode.routed i.record r size)) m := by
  obtain ⟨size,evidence⟩ := evidence_of_compared dec good pub same
  exact ⟨size,h.found,h.data,evidence,h.peers,h.ready⟩

end Discv5.OnHandshake
