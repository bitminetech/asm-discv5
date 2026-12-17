import ImportedProofs.Discv5OnPong.Space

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

open LookupAdvance (Unchanged)
variable {code : Address → Prop}

def Setup (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, borrow l code q ∨ Reply.Data l q → n.read8 q = m.read8 q

theorem Setup.same (h : Setup l code m n) : Unchanged l m n :=
  fun q hit => h q (.inr hit)

theorem Setup.trans (h : Setup l code m n) (k : Setup l code n t) : Setup l code m t :=
  fun q hit => (k q hit).trans (h q hit)

theorem Bounds.link_inside (g : Bounds l code) (arch : l.isa = .x86_64) :
    Within ⟨top l-8#64,8⟩ (outer l) := by
  have size : (outer l).bytes = 64 := by unfold outer LookupStart.own; rw [arch]
  have lim := g.child.valid
  change (outer l).base.toNat + (outer l).bytes ≤ 2^64 at lim
  have short : top l - 8#64 = (outer l).base + BitVec.ofNat 64 56 := by
    rw [top,size,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [short]
  exact offset_within lim (by omega : 56+8 ≤ (outer l).bytes) (by decide)

theorem Bounds.x86_align (g : Bounds l code) (v : l.Valid d) (arch : l.isa = .x86_64) :
    (top l - 8#64).toNat % 16 = 8 := by
  have eq := g.top_nat
  have size : (outer l).bytes = 64 := by unfold outer LookupStart.own; rw [arch]
  have align := g.aligned v
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega)]
  change ((top l).toNat - 8) % 16 = 8
  omega

theorem Bounds.link_free (g : Bounds l code) (v : Space l d (reserve l code)) (arch : l.isa = .x86_64)
    (protect : borrow l code q ∨ Reply.Data l q) : ¬ (Region.mk (top l-8#64) 8).Contains q := by
  intro hit
  have area := (g.link_inside arch).2 _ hit
  rcases protect with kept | data
  · exact g.child.separate _ kept area
  · exact (v.text _ (.inl (.inr area))).2 (.inr data)

theorem in_word {r : Region} (v : r.Valid) (fit : j < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ v j fit

end Discv5.OnPong
