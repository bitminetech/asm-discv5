import ImportedProofs.Discv5HandleMessage.Retained

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}


open PacketEncode (SameBytes)
open SendMessage (Within offset_within slot_kept generator_preserved)
open RequestDispatch (Core record record_inside)
open OnPong (SameId bytesAt)
variable {id : ByteArray} {d : SendMessage.Input} {n : Memory} {p : Word}

def childLayout (l : Layout) (sp : Word) : Layout := {l with sp := sp}

theorem Stored.child (h : Stored l m body id xs) (sp : Word) :
    Stored (childLayout l sp) m body id xs := by
  obtain ⟨rs,parsed,t,root⟩ := h.rows
  exact ⟨h.small,⟨h.identifier.size,h.identifier.bytes⟩,h.padding,h.reply,
    rs,parsed,⟨t.small,t.well,t.output,t.encoded⟩,root⟩

namespace Retained
variable (h : Retained l m n)
include h

theorem child (sp : Word) : Retained (childLayout l sp) m n :=
  ⟨h.state,h.actions,h.header,h.sender⟩

theorem core (v : l.Valid d) (source : Core m l d) : Core n l d := by
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have slots (k : Nat) (hk : k < 256) : SameBytes m n (l.slot k) :=
    h.state.inside ((Layout.slot_inside v hk).trans (Layout.session_inside v))
  have src : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  have header (k : Nat) (fit : k+8 ≤ 64) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    h.header.word k fit
  refine ⟨source.udp,(header 16 (by decide)).trans source.ptr,
    (h.actions.first (by omega)).trans source.capacity,
    (h.actions.word 16 enough).trans source.used,
    (header 8 (by decide)).trans source.state,(header 24 (by decide)).trans source.now,
    (h.state.inside (d := l.sourceId) src).initial_bytes
      (by change d.localId.toList.length ≤ 32; simp) source.source,
    generator_preserved v source.random h.state,?_,
    (h.header.first (show 8 ≤ 64 by decide)).trans source.size,(h.actions.word 8 (by omega)).trans source.offset⟩
  intro k hk
  obtain ⟨slot,counter,key⟩ := source.slots k hk
  exact ⟨slot_kept (slots k hk) slot,((slots k hk).word 104 (Nat.le_refl 112)).trans counter,
    (h.state.inside (d := l.writeKey k) (Layout.field_state v hk).2.1).initial_bytes
      (by change (d.sessions k).writeKey.toList.length ≤ 16; simp) key⟩

theorem peer : SameId (bytesAt n (l.scratch.base+176)) (bytesAt m (l.scratch.base+176)) :=
  fun k hk => h.sender.octet k hk

theorem address : SameId (bytesAt n (l.scratch.base+32)) (bytesAt m (l.scratch.base+32)) :=
  fun k hk => h.endpoint.octet k hk

theorem distances (v : l.Valid d) (i : OnNodes.Input) :
    n.read8 ((record l (OnNodes.indexOf i)).base+136) =
      m.read8 ((record l (OnNodes.indexOf i)).base+136) := by
  have bound : OnNodes.indexOf i < 32 := by
    unfold OnNodes.indexOf
    cases e : OnNodes.matched i with
    | none => decide
    | some j => exact (OnNodes.matched_valid e).1
  exact (h.state.inside (record_inside v bound)).octet 136 (show 136 < 152 by decide)

theorem row_limit (v : l.Valid d) {i : OnNodes.Input}
    (small : ∀ k, OnNodes.selected i = some k → k < 4)
    (old : OnNodes.BoundedRow l i m) : OnNodes.BoundedRow l i n := by
  intro k pick
  let idx : Fin 4 := ⟨k,small k pick⟩
  have addr : OnNodes.lookupAddr l i = (LookupAdvance.lookupArea l idx).base := by
    rw [OnNodes.lookupAddr,pick]; rfl
  have eq := (h.state.inside (LookupAdvance.lookup_inside v idx)).word 48
    (show 48+8 ≤ 1848 by decide)
  have bound := old k pick
  rw [addr] at bound ⊢
  exact le_of_eq_of_le (congrArg BitVec.toNat eq) bound

end Retained
end Discv5.HandleMessage
