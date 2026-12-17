import ImportedProofs.Discv5OnPong.Loans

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

variable {r : Word}

theorem Decoded.cell (h : Decoded m l a) (live : field l a r ≠ 0#64) :
    ∃ x, Describes l m (field l a r) x := by
  cases e : a.children[r.toNat]? with
  | none => exact False.elim (live (field_missing l e))
  | some x => exact ⟨x,(h.child r x e).2⟩

theorem Decoded.readable (h : Decoded m l a) (v : l.Valid d)
    (live : field l a r ≠ 0#64) : (Region.mk (field l a r) 24).Valid := by
  have sub := (h.field_in v live).1
  change (field l a r).toNat + 32 ≤ 2^64 at sub
  change (field l a r).toNat + 24 ≤ 2^64
  omega

theorem Decoded.field_alignment (h : Decoded m l a) (v : l.Valid d) (live : field l a r ≠ 0#64) :
    (field l a r).toNat % 8 = 0 := by
  cases e : a.children[r.toNat]? with
  | none => exact False.elim (live (field_missing l e))
  | some x =>
    rw [field_hit l e,h.location_nat v (first_bounds e),h.origin_nat v]
    have offset := h.aligned
    have base := v.scratch.2
    omega

theorem Decoded.span (h : Decoded m l a) (v : l.Valid d) (live : field l a r ≠ 0#64)
    (tag : m.read64 (field l a r) = 1#64) (small : (width m (field l a r)).toNat ≤ 8)
    (pos : 0 < (width m (field l a r)).toNat) :
    l.scratch.base.toNat + 9408 + (start m (field l a r)).toNat +
      (width m (field l a r)).toNat ≤ 2^64 := by
  obtain ⟨_,cell⟩ := h.cell live
  exact cell.no_wrap v ⟨tag,by omega,pos⟩

end Discv5.OnPong
