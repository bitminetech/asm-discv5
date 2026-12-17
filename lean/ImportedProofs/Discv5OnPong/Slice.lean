import ImportedProofs.Discv5OnPong.Settlement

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


open SendMessage (queueUsed)
variable {a b c e : Nat} {w : Word}

def piece (l : Layout) (d : SendMessage.Input) (off len : Nat) := atOffset (slot l d) off len

def baseAt (l : Layout) (d : SendMessage.Input) (off : Nat) :=
  (slot l d).base + BitVec.ofNat 64 off

structure Edit (l : Layout) (d : SendMessage.Input) (a b : Nat) (m n : Memory) : Prop where
  positive : 0 < b
  inside : a+b ≤ 80
  outside : ∀ z, Reply.Data l z → ¬ (piece l d a b).Contains z → n.read8 z = m.read8 z

structure Patch (l : Layout) (code : Address → Prop) (q w : Word) (m n : Memory) : Prop where
  value : n.read64 q = w
  outside : ∀ z, footprint l code z → ¬ (Region.mk q 8).Contains z → n.read8 z = m.read8 z

theorem Patch.hold (h : Patch l code q w m n) (g : Bounds l code)
    (area : Within (Region.mk q 8) l.actions) :
    ∀ z, borrow l code z → n.read8 z = m.read8 z :=
  fun z hit => h.outside z (g.held hit).1 (fun bad => g.apart z hit (.inr (.inr (area.2 z bad))))

theorem patch_edit (g : Bounds l code) (h : Patch l code (baseAt l d a) w m n)
    (fit : a+8 ≤ 80) : Edit l d a 8 m n :=
  ⟨by decide,fit,fun z hit => h.outside z (g.data hit).1⟩

theorem piece_in (v : l.Valid d) (room : 80 ≤ d.capacity - 24 - d.used)
    (fit : a+b ≤ 80) (pos : 0 < b) : Within (piece l d a b) l.actions :=
  (offset_within (slot_in v room).1.1 fit pos).trans (slot_in v room).1

theorem Edit.keep (h : Edit l d a b m n) (v : l.Valid d)
    (room : 80 ≤ d.capacity - 24 - d.used) (fit : c+e ≤ 80) (pos : 0 < e)
    (gap : c+e ≤ a ∨ a+b ≤ c) : SameBytes m n (piece l d c e) := by
  have sub := piece_in v room fit pos
  have valid := (slot_in v room).1.1
  have apart : (piece l d c e).Disjoint (piece l d a b) := by
    rcases gap with left|right
    · exact offsets_apart valid left h.inside pos h.positive
    · exact SendMessage.disjoint_flip (offsets_apart valid right fit h.positive pos)
  exact ⟨sub.1,fun z hit => h.outside z (.inr (.inr (sub.2 z hit))) (fun bad => apart z ⟨hit,bad⟩)⟩

theorem Edit.one (h : Edit l d a b m n) (v : l.Valid d)
    (room : 80 ≤ d.capacity - 24 - d.used) (fit : c < 80)
    (gap : c < a ∨ a+b ≤ c) : n.read8 (baseAt l d c) = m.read8 (baseAt l d c) := by
  have eq := (h.keep v room (by omega : c+1 ≤ 80) (by decide) gap).octet 0 (by change 0 < 1; decide)
  simp only [BitVec.add_zero] at eq
  exact eq

theorem Changed.extend (h : Changed l d m n) (v : l.Valid d) (edit : Edit l d a b n t) :
    Changed l d m t := by
  have sub := slot_in v h.room
  have field := offset_within sub.1.1 edit.inside edit.positive
  have used := (SendMessage.queue_used_region v).2
  have stable : SameBytes n t (queueUsed l) :=
    ⟨used.1,fun z inside => edit.outside z (.inr (.inr (used.2 z inside)))
      (fun bad => sub.2 z ⟨inside,field.2 z bad⟩)⟩
  exact ⟨h.room,(stable.first (Nat.le_refl 8)).trans h.used,
    fun z data no free => (edit.outside z data (fun bad => free (field.2 z bad))).trans
      (h.untouched z data no free)⟩

theorem Changed.keep (h : Changed l d m n) (v : l.Valid d) (same : Unchanged l n t) :
    Changed l d m t := by
  have used := (SendMessage.queue_used_region v).2
  have stable : SameBytes n t (queueUsed l) :=
    ⟨used.1,fun z inside => same z (.inr (.inr (used.2 z inside)))⟩
  exact ⟨h.room,(stable.first (Nat.le_refl 8)).trans h.used,
    fun z data no free => (same z data).trans (h.untouched z data no free)⟩

end Discv5.OnPong
