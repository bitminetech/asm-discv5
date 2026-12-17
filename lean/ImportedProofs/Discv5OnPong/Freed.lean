import ImportedProofs.Discv5OnPong.Unchanged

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

namespace Retired
variable (h : Retired l i d j m n)
include h

theorem request (b : Nat) (hb : b < 152) :
    let base := (record l j).base
    n.read8 (base + BitVec.ofNat 64 b) = if b = 124 then 0 else m.read8 (base + BitVec.ofNat 64 b) := by
  let z := (record l j).base + BitVec.ofNat 64 b
  have here : (record l j).Contains z := mem_byte (record_inside h.valid h.bound).1 hb
  have apart (a : Nat) (ha : a < NodeFind.slotCount) (off : Nat) (lo : 106 ≤ off) (hi : off < 109) :
      z ≠ member l a + BitVec.ofNat 64 off := by
    intro eq
    have sub := offset_within (node_inside h.valid ha).1 (by decide : 106+3 ≤ 448) (by decide)
    apply RequestEnd.node_apart h.valid ha ⟨j,h.bound⟩ z
    exact ⟨sub.2 _ (eq.symm ▸ changed_cell h.valid ha lo hi),here⟩
  have addr : (z = (record l j).base+124) = (b = 124) := by
    change (_ + BitVec.ofNat 64 b = _ + BitVec.ofNat 64 124) = _
    apply propext
    constructor
    · intro eq
      have drop := congrArg (fun a : Word => a - (record l j).base) eq
      have cancel (x y : Word) : x+y-x = y := by rw [BitVec.add_comm,BitVec.add_sub_cancel]
      dsimp only at drop
      rw [cancel,cancel] at drop
      have bv := congrArg BitVec.toNat drop
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by decide)] at bv
      exact bv
    · intro eq; rw [eq]
  change n.read8 z = if b = 124 then 0 else m.read8 z
  rw [h.written z (.inl ((record_inside h.valid h.bound).2 z here)),
    retireStores,List.foldl_cons,effect]
  simp only [addr]
  cases e : found i j with
  | none => rfl
  | some a =>
    have hk := ((NodeFind.reference_is_first _ _ _).mp e).1
    have a6 : z ≠ member l a+106 := apart a hk 106 (by decide) (by decide)
    have a7 : z ≠ member l a+107 := apart a hk 107 (by decide) (by decide)
    have a8 : z ≠ member l a+108 := apart a hk 108 (by decide) (by decide)
    simp only [List.foldl_cons,List.foldl_nil,effect,if_neg a6,if_neg a7,if_neg a8]

theorem free : RequestDispatch.marker n l j = 0 := by
  have eq := h.request 124 (by decide)
  exact eq.trans (if_pos rfl)

theorem request_id : SameId (bytesAt n (record l j).base) (bytesAt m (record l j).base) :=
  fun b hb => (h.request b (by omega)).trans (if_neg (by omega))

theorem not_full : RequestStart.vacant (sendLayout l) n ≠ none := by
  intro no
  exact RequestStart.exhausted no j (Nat.zero_le _) h.bound h.free

end Retired

theorem member_start (s : Space (sendLayout l) d (borrow l code)) (hk : k < NodeFind.slotCount)
    (core : Core n l d) (node : Node n (member l k) d) :
    RequestStart.EntryData (sendLayout l) (ask l k) d (borrow l code) n := by
  have v := s.valid
  have top := node_inside v hk
  have sub := offset_within (off := 0) (n := 104) top.1 (by change 0+104 ≤ 448; decide) (by decide)
  have eq : atOffset (nodeAreaAt (sendLayout l) k) 0 104 = ⟨member l k,104⟩ := by
    unfold atOffset
    rw [member_base]
    simp [member,ask,sendLayout]
  rw [eq] at sub
  have inside := sub.trans top
  have max : (sendLayout l).stateArea.bytes = 245392 := rfl
  change k < 442 at hk
  have apart : (nodeAreaAt (sendLayout l) k).Disjoint (requestTable (sendLayout l)) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  refine ⟨s,by change (1 : Word).toNat ≤ 3; decide,?_,node,
    ⟨inside.1,fun z hit => (s.data (.inl (inside.2 z hit))).1,
    fun z hit => (s.data (.inl (inside.2 z hit))).2.2,
    fun z hit => apart z ⟨sub.2 z hit.1,hit.2⟩⟩,
    fun z hit => (s.data (.inl (inside.2 z hit.1))).2.1 hit.2⟩
  exact ⟨core.udp,core.ptr,core.capacity,core.used,core.state,core.now,core.source,
    ⟨core.random.seed,core.random.cursor⟩,core.slots,core.size,core.offset⟩

end Discv5.OnPong
