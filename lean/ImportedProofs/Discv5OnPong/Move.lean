import ImportedProofs.Discv5OnPong.Loans
import ImportedProofs.Discv5RequestDispatch.Transfer
import ImportedProofs.Discv5OnPong.Below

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

variable {src : Word} {off len : Nat}

structure Move (l : Layout) (d : SendMessage.Input) (off : Nat) (src : Word) (len : Nat) : Prop where
  room : 80 ≤ d.capacity - 24 - d.used
  positive : 0 < len
  inside : off+len ≤ 80
  input : Within ⟨src,len⟩ l.scratch

theorem slot_nonzero (v : l.Valid d) (room : 80 ≤ d.capacity-24-d.used) :
    (slot l d).base ≠ 0 := by
  have size := v.queue
  have loc := offset_nat v.actions.1 (by omega : 24+d.used+80 ≤ l.actions.bytes) (by decide)
  intro bad
  change (slot l d).base.toNat = _ at loc
  rw [bad] at loc
  simp at loc
  omega

theorem scratch_sender (v : l.Valid d) : Within ⟨l.scratch.base+176,32⟩ l.scratch :=
  offset_within v.scratch.1 (off := 176) (by have := v.room; omega) (by decide)

namespace Move
variable (h : Move l d off src len) (v : l.Valid d) (g : Bounds l code)
include h v

theorem output : Within ⟨baseAt l d off,len⟩ l.actions :=
  piece_in v h.room h.inside h.positive

theorem apart : (⟨src,len⟩ : Region).Disjoint ⟨baseAt l d off,len⟩ :=
  fun z hit => v.scratchActions z ⟨h.input.2 z hit.1,(h.output v).2 z hit.2⟩

include g in
theorem text {r : Baseline.Region} (img : ∀ z, r.Contains z → code z) :
    r.Disjoint ⟨baseAt l d off,len⟩ :=
  fun z hit put => g.apart z (.inl (img z hit)) (.inr (.inr ((h.output v).2 z put)))

theorem inside_at (j : Nat) (hj : j < len) :
    (⟨src,len⟩ : Region).Contains (src + BitVec.ofNat 64 j) ∧
    (⟨baseAt l d off,len⟩ : Region).Contains (baseAt l d off + BitVec.ofNat 64 j) := by
  have atByte (z : Word) (ok : (⟨z,len⟩ : Region).Valid) :
      (⟨z,len⟩ : Region).Contains (z+BitVec.ofNat 64 j) := by
    change z.toNat+len ≤ 2^64 at ok
    simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show z.toNat+j < 2^64 by omega)]
    omega
  exact ⟨atByte _ h.input.1,atByte _ (h.output v).1⟩

include g in
theorem area (j : Nat) (hj : j < len) :
    footprint l code (baseAt l d off + BitVec.ofNat 64 j) :=
  (g.data (.inr (.inr ((h.output v).2 _ (h.inside_at v j hj).2)))).1

include g in
theorem copied (setup : Setup l code m n)
    (path : Copied l (reserve l code) (baseAt l d off) src len n t) :
    (∀ q, borrow l code q → t.read8 q = n.read8 q) ∧ Edit l d off len m t ∧
    (∀ j < len, t.read8 (baseAt l d (off+j)) = m.read8 (src+BitVec.ofNat 64 j)) := by
  refine ⟨fun z hit => path.stable z (g.held hit).1
    (fun bad => g.apart z hit (.inr (.inr ((h.output v).2 z bad)))),
    ⟨h.positive,h.inside,fun z hit miss => (path.stable z (g.data hit).1 miss).trans (setup.same z hit)⟩,?_⟩
  intro j hj
  have read := (path.byte j hj).trans (setup.same _ (.inr (.inl (h.input.2 _ (h.inside_at v j hj).1))))
  simpa only [baseAt,BitVec.ofNat_add,BitVec.add_assoc] using read

end Move
end Discv5.OnPong
