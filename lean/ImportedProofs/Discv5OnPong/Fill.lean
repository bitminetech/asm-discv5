import ImportedProofs.Discv5OnPong.Slice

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

variable {o : Observation} {a b : Nat}

structure Reserved (l : Layout) (d : SendMessage.Input) (m n : Memory) : Prop where
  changed : Changed l d m n
  bytes : ∀ k < 80, n.read8 (baseAt l d k) = (reserved d).byte k

structure Partial (l : Layout) (d : SendMessage.Input) (m n : Memory) : Prop where
  changed : Changed l d m n
  header : ∀ k < 16, n.read8 (baseAt l d k) = (reserved d).byte k

structure Addressed (l : Layout) (d : SendMessage.Input) (o : Observation) (m n : Memory) : Prop
    extends Partial l d m n where
  port : n.read64 (baseAt l d 16) = o.port
  family : n.read64 (baseAt l d 24) = o.family

structure Filled (l : Layout) (d : SendMessage.Input) (o : Observation) (m n : Memory) : Prop
    extends Addressed l d o m n where
  ip : ∀ k (hk : k < o.bytes.length), n.read8 (baseAt l d (32+k)) = o.bytes[k]
  padding : ∀ k, o.bytes.length ≤ k → k < 16 → n.read8 (baseAt l d (32+k)) = 0

def EmptyIP (l : Layout) (d : SendMessage.Input) (n : Memory) :=
  ∀ k < 16, n.read8 (baseAt l d (32+k)) = 0

theorem Reserved.empty (r : Reserved l d m n) : EmptyIP l d n := by
  intro k hk
  rw [r.bytes _ (by omega)]
  rw [Action.Reservation.byte,Action.actionHeader,if_neg (by omega),if_neg (by omega)]

theorem Partial.extend (p : Partial l d m n) (v : l.Valid d)
    (edit : Edit l d a b n t) (low : 16 ≤ a) : Partial l d m t :=
  ⟨p.changed.extend v edit,fun k hk =>
    (edit.one v p.changed.room (by omega : k < 80) (.inl (by omega))).trans (p.header k hk)⟩

theorem EmptyIP.extend (p : EmptyIP l d n) (v : l.Valid d) (room : 80 ≤ d.capacity-24-d.used)
    (edit : Edit l d a b n t) (hi : a+b ≤ 32) : EmptyIP l d t :=
  fun k hk => (edit.one v room (by omega : 32+k < 80) (.inr (by omega))).trans (p k hk)

theorem Addressed.extend (p : Addressed l d o m n) (v : l.Valid d)
    (edit : Edit l d a b n t) (low : 32 ≤ a) : Addressed l d o m t :=
  ⟨p.toPartial.extend v edit (by omega),
    ((edit.keep v p.changed.room (by decide : 16+8 ≤ 80) (by decide) (.inl (by omega))).first
      (Nat.le_refl 8)).trans p.port,
    ((edit.keep v p.changed.room (by decide : 24+8 ≤ 80) (by decide) (.inl low)).first
      (Nat.le_refl 8)).trans p.family⟩

theorem Reserved.set (r : Reserved l d m n) (v : l.Valid d) (g : Bounds l code)
    {u : Memory} (one : Patch l code (baseAt l d 16) o.port n u)
    (two : Patch l code (baseAt l d 24) o.family u t) :
    Addressed l d o m t ∧ EmptyIP l d t := by
  have put := patch_edit g one (by decide)
  have version := patch_edit g two (by decide)
  have begin : Partial l d m n := ⟨r.changed,fun k hk => r.bytes k (by omega)⟩
  have same := version.keep v r.changed.room (by decide : 16+8 ≤ 80) (by decide) (.inl (by decide))
  have zero := r.empty.extend v r.changed.room put (by decide)
  exact ⟨⟨(begin.extend v put (by decide)).extend v version (by decide),
    (same.first (Nat.le_refl 8)).trans one.value,two.value⟩,zero.extend v r.changed.room version (by decide)⟩

theorem Addressed.fill (h : Addressed l d o m n) (v : l.Valid d)
    (empty : EmptyIP l d n) (edit : Edit l d 32 o.bytes.length n t)
    (bytes : ∀ k (hk : k < o.bytes.length), t.read8 (baseAt l d (32+k)) = o.bytes[k]) :
    Filled l d o m t :=
  ⟨h.extend v edit (by decide),bytes,fun k lo hi =>
    (edit.one v h.changed.room (by omega : 32+k < 80) (.inr (by omega))).trans (empty k hi)⟩

theorem Filled.commit (h : Filled l d o m n) (v : l.Valid d) (size : o.bytes.length ≤ 16)
    (edit : Edit l d 48 32 n t) (sender : ∀ k < 32, t.read8 (baseAt l d (48+k)) = i.sender k)
    (valid : observation i.query = some o) : Publication l i d m t := by
  have p := h.toAddressed.extend v edit (by decide)
  have same (k : Nat) (hk : k < 16) :=
    edit.one v h.changed.room (by omega : 32+k < 80) (.inl (by omega))
  exact .sent o valid p.changed ⟨p.header,p.port,p.family,fun k hk =>
    (same k (by omega)).trans (h.ip k hk),fun k lo hi =>
    (same k hi).trans (h.padding k lo hi),sender⟩

end Discv5.OnPong
