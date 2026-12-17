import ImportedProofs.Discv5OnFindNode.Space

namespace Discv5.OnFindNode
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

open NodesPack (outer Unchanged)
variable {code : Address → Prop}

def Setup (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, borrow l code q ∨ Reply.Data l q → n.read8 q = m.read8 q

theorem Setup.same (h : Setup l code m n) : Unchanged l m n :=
  fun q hit => h q (.inr hit)

theorem Setup.trans (h : Setup l code m n) (k : Setup l code n t) : Setup l code m t :=
  fun q hit => (k q hit).trans (h q hit)

theorem Bounds.outer_nat (g : Bounds l code) :
    (outer l).base.toNat = l.sp.toNat + (Reply.upper l).bytes +
      (NodesSend.outer l).bytes + l.linkBytes := by
  have pos : 0 < (outer l).bytes := by unfold outer; cases l.isa <;> simp
  have hi := g.child.top
  change (NodesPack.level l + BitVec.ofNat 64 l.linkBytes).toNat = _
  rw [BitVec.toNat_add,g.child.level_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Bounds.aligned (g : Bounds l code) (v : l.Valid d) : (top l).toNat % 16 = 0 := by
  rw [g.top_nat,g.outer_nat]
  have h := v.stackAlign
  change (l.sp.toNat + (Reply.upper l).bytes + (Reply.upper l).bytes +
    l.linkBytes + (outer l).bytes) % 16 = 0
  cases arch : l.isa <;>
    simp only [Layout.linkBytes,Reply.upper,outer,arch] at h ⊢
  · change l.sp.toNat % 16 = 0 at h
    change (l.sp.toNat + 96 + 96 + 0 + 96) % 16 = 0
    omega
  · change l.sp.toNat % 16 = 8 at h
    change (l.sp.toNat + 64 + 64 + 8 + 80) % 16 = 0
    omega
  · change l.sp.toNat % 16 = 0 at h
    change (l.sp.toNat + 112 + 112 + 0 + 112) % 16 = 0
    omega

theorem Bounds.link_inside (g : Bounds l code) (arch : l.isa = .x86_64) :
    Within ⟨top l-8#64,8⟩ (outer l) := by
  have size : (outer l).bytes = 80 := by unfold outer; rw [arch]
  have lim := g.child.valid
  change (outer l).base.toNat + (outer l).bytes ≤ 2^64 at lim
  have short : top l - 8#64 = (outer l).base + BitVec.ofNat 64 72 := by
    rw [top,size,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [short]
  exact offset_within lim (by omega : 72+8 ≤ (outer l).bytes) (by decide)

theorem Bounds.x86_align (g : Bounds l code) (v : l.Valid d) (arch : l.isa = .x86_64) :
    (top l - 8#64).toNat % 16 = 8 := by
  have eq := g.top_nat
  have size : (outer l).bytes = 80 := by unfold outer; rw [arch]
  have align := g.aligned v
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega)]
  change ((top l).toNat - 8) % 16 = 8
  omega

theorem Bounds.link_free (g : Bounds l code) (v : l.Valid d) (arch : l.isa = .x86_64)
    (protect : borrow l code q ∨ Reply.Data l q) : ¬ (Region.mk (top l-8#64) 8).Contains q := by
  intro hit
  have area := (g.link_inside arch).2 _ hit
  rcases protect with kept | data
  · exact g.child.outside _ kept area
  · exact (g.child.data v data).2.1 area

theorem in_word {r : Region} (v : r.Valid) (fit : j < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ v j fit

end Discv5.OnFindNode
