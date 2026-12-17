import ImportedProofs.Discv5OnPong.Patch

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

open RequestEnd (Writes)

structure Retired (l : Layout) (i : Input) (d : SendMessage.Input) (j : Nat) (m n : Memory) : Prop where
  valid : l.Valid d
  bound : j < 32
  written : Writes l m n (retireStores l i j)

namespace Retired
variable (h : Retired l i d j m n)
include h

theorem outside {a : Region} (valid : a.Valid)
    (data : ∀ z, a.Contains z → Reply.Data l z)
    (apart : a.Disjoint l.stateArea) : SameBytes m n a := by
  refine ⟨valid,fun z hit => preserved_cell h.valid h.written h.bound (data z hit) ⟨?_,?_⟩⟩
  · exact fun bad => apart z ⟨hit,(table_inside h.valid).2 _ bad⟩
  · intro k small bad
    exact apart z ⟨hit,(RequestEnd.field_inside h.valid small
      (by decide : 106+3 ≤ 448) (by decide)).2 _ bad⟩

theorem scratch : SameBytes m n l.scratch :=
  h.outside h.valid.scratch.1 (fun _ b => .inr (.inl b)) (SendMessage.disjoint_flip h.valid.stateScratch)

theorem actions : SameBytes m n l.actions :=
  h.outside h.valid.actions.1 (fun _ b => .inr (.inr b)) (SendMessage.disjoint_flip h.valid.stateActions)

theorem state {off len : Nat} (size : off+len ≤ 233136) (pos : 0 < len)
    (gap : off+len ≤ 2096 ∨ 200112 ≤ off) : SameBytes m n (atOffset l.stateArea off len) := by
  have v := h.valid
  have max : l.stateArea.bytes = 245392 := rfl
  have field := offset_within v.state.1 (off := off) (n := len) (by omega) pos
  have sep : (atOffset l.stateArea off len).Disjoint (requestTable l) :=
    offsets_apart v.state.1 size (by omega) pos (by decide)
  refine ⟨field.1,fun z hit => preserved_cell v h.written h.bound (.inl (field.2 z hit))
    ⟨fun b => sep z ⟨hit,b⟩,?_⟩⟩
  intro k small bad
  change k < 442 at small
  have disjoint : (atOffset l.stateArea off len).Disjoint (nodeAreaAt l k) := by
    rcases gap with left|right
    · exact offsets_apart v.state.1 (by omega) (by omega) pos (by decide)
    · exact SendMessage.disjoint_flip (offsets_apart v.state.1 (by omega) (by omega) (by decide) pos)
  exact disjoint z ⟨hit,(offset_within (node_inside v small).1
    (by decide : 106+3 ≤ 448) (by decide)).2 _ bad⟩

theorem core (old : Core m l d) : Core n l d :=
  Transport.same ⟨h.scratch,h.state (by decide) (by decide) (.inl (by decide)),
    h.state (by decide) (by decide) (.inl (by decide)),h.state (by decide) (by decide) (.inl (by decide)),
    h.state (by decide) (by decide) (.inr (by decide))⟩ h.valid old h.actions

theorem field {off len : Nat} (small : k < NodeFind.slotCount)
    (size : off+len ≤ 448) (pos : 0 < len) (gap : off+len ≤ 106 ∨ 109 ≤ off) :
    SameBytes m n ⟨member l k + BitVec.ofNat 64 off,len⟩ := by
  have v := h.valid
  have sub := RequestEnd.field_inside v small size pos
  have max : l.stateArea.bytes = 245392 := rfl
  have hk : k < 442 := small
  have sep : (nodeAreaAt l k).Disjoint (requestTable l) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  rw [← member_base]
  change SameBytes m n (RequestEnd.field l k off len)
  refine ⟨sub.1,fun z hit => preserved_cell v h.written h.bound (.inl (sub.2 z hit)) ⟨?_,?_⟩⟩
  · exact fun bad => sep z ⟨(offset_within (node_inside v small).1 size pos).2 z hit,bad⟩
  · intro b hb bad
    exact RequestEnd.fields_apart v small hb size (by decide : 106+3 ≤ 448) pos (by decide)
      gap z ⟨hit,bad⟩

theorem first (small : k < NodeFind.slotCount) : SameBytes m n ⟨member l k,104⟩ := by
  simpa using h.field small (by decide : 0+104 ≤ 448) (by decide) (.inl (by decide))

theorem marker (small : k < NodeFind.slotCount) :
    n.read8 (member l k+104) = m.read8 (member l k+104) := by
  have eq := (h.field small (by decide : 104+1 ≤ 448) (by decide) (.inl (by decide))).octet 0 (by simp)
  simp only [BitVec.add_zero] at eq
  exact eq

theorem sequence (small : k < NodeFind.slotCount) :
    n.read64 (member l k+112) = m.read64 (member l k+112) :=
  (h.field small (by decide : 112+8 ≤ 448) (by decide) (.inr (by decide))).first (Nat.le_refl 8)

end Retired
end Discv5.OnPong
