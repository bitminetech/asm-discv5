import ImportedProofs.Discv5RequestEnd.Routing
import ImportedProofs.Discv5RequestEnd.Effects
import ImportedProofs.Discv5OnPong.Change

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

open RequestEnd (Writes effect)

def found (i : Input) (j : Nat) := NodeFind.reference i.nodes (i.requests j).nodeId

def retireStores (l : Layout) (i : Input) (j : Nat) : List RequestEnd.Store :=
  .byte ((record l j).base+124) 0 :: match found i j with
  | none => []
  | some k => [.byte (member l k+108) 0,.byte (member l k+106) 1,.byte (member l k+107) 0]

theorem retire_reference (l : Layout) (i : Input) (d : SendMessage.Input) (j : Nat) :
    RequestEnd.reference (ending l i d j) = ⟨retireStores l i j,none⟩ := by
  have yes : (ending l i d j).purpose = 2 := rfl
  have eq : RequestEnd.peer (ending l i d j) = found i j := rfl
  rw [RequestEnd.reference,RequestEnd.follow,if_pos yes]
  change (let out : RequestEnd.Result :=
    ⟨((RequestEnd.peer (ending l i d j)).map (RequestEnd.checked (ending l i d j))).getD [],none⟩
    {out with writes := .byte ((record l j).base+124) 0 :: out.writes}) = _
  rw [eq,retireStores]
  cases found i j with
  | none => rfl
  | some k =>
    have good : (ending l i d j).success ≠ 0 := by change (1 : Word) ≠ 0; decide
    simp only [Option.map_some,Option.getD_some,RequestEnd.checked,if_pos good]
    rfl

theorem retired (h : RequestEnd.Outcome l (fun _ => d) d (borrow l code) m n
    (RequestEnd.reference (ending l i d j))) : Writes l m n (retireStores l i j) := by
  rw [retire_reference] at h
  cases h with
  | direct w => exact w

def ClearOf (l : Layout) (q : Word) :=
  ¬ (requestTable l).Contains q ∧
    ∀ k < NodeFind.slotCount, ¬ (RequestEnd.field l k 106 3).Contains q

theorem changed_cell (v : l.Valid d) (hk : k < NodeFind.slotCount) {b : Nat}
    (lo : 106 ≤ b) (hi : b < 109) :
    (RequestEnd.field l k 106 3).Contains (member l k+BitVec.ofNat 64 b) := by
  have e := RequestEnd.field_inside v hk (by decide : 106+3 ≤ 448) (by decide)
  have q := mem_byte e.1 (j := b-106) (by change b-106 < 3; omega)
  rw [RequestEnd.field,atOffset,member_base] at q
  simp only [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo] at q
  rw [RequestEnd.field,atOffset,member_base]
  exact q

theorem preserved_cell (v : l.Valid d) (w : Writes l m n (retireStores l i j))
    (lt : j < 32) (data : Reply.Data l q) (apart : ClearOf l q) :
    n.read8 q = m.read8 q := by
  have free : q ≠ (record l j).base+124 := by
    intro bad
    apply apart.1
    rw [bad]
    exact (inside_table v lt).2 _ (mem_byte (record_inside v lt).1 (j := 124) (by change 124 < 152; decide))
  rw [w q data,retireStores,List.foldl_cons,effect,if_neg free]
  cases e : found i j with
  | none => rfl
  | some a =>
    have hk := ((NodeFind.reference_is_first _ _ _).mp e).1
    have miss (b : Nat) (lo : 106 ≤ b) (hi : b < 109) :
        q ≠ member l a+BitVec.ofNat 64 b := by
      intro eq
      exact apart.2 _ hk (eq.symm ▸ changed_cell v hk lo hi)
    have a6 : q ≠ member l a+106 := miss 106 (by decide) (by decide)
    have a7 : q ≠ member l a+107 := miss 107 (by decide) (by decide)
    have a8 : q ≠ member l a+108 := miss 108 (by decide) (by decide)
    simp only [List.foldl_cons,List.foldl_nil,effect,if_neg a6,if_neg a7,if_neg a8]

end Discv5.OnPong
