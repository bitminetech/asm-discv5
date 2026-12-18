import ImportedProofs.Discv5Timers.Spill
namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}


open SendMessage (Within offset_within)
open LookupAdvance (Unchanged outer Envelope)
variable {q : Word} {t : Memory}

def Setup (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, borrow l code q ∨ Reply.Data l q → n.read8 q = m.read8 q

theorem Setup.same (h : Setup l code m n) : Unchanged l m n :=
  fun q hit => h q (.inr hit)

theorem Setup.trans (h : Setup l code m n) (k : Setup l code n t) : Setup l code m t :=
  fun q hit => (k q hit).trans (h q hit)

theorem Bounds.link_inside (g : Bounds l code) (arch : l.isa = .x86_64) :
    Within ⟨top l-8#64,8⟩ (LookupStart.own l) := by
  have size : (LookupStart.own l).bytes = 64 := by unfold LookupStart.own; rw [arch]
  have lim := g.child.valid
  change (LookupStart.own l).base.toNat + (LookupStart.own l).bytes ≤ 2^64 at lim
  have short : top l - 8#64 = (LookupStart.own l).base + BitVec.ofNat 64 56 := by
    rw [top,size,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [short]
  exact offset_within lim (by omega : 56+8 ≤ (LookupStart.own l).bytes) (by decide)

theorem Bounds.x86_align (g : Bounds l code) (v : l.Valid d) (arch : l.isa = .x86_64) :
    (top l - 8#64).toNat % 16 = 8 := by
  have eq := g.top_nat
  have size : (LookupStart.own l).bytes = 64 := by unfold LookupStart.own; rw [arch]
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

theorem Bounds.advance (g : Bounds l code) :
    Envelope (advanceLayout l) (borrow l code) := by
  have room : (LookupStart.top l).toNat + (LookupStart.own l).bytes ≤ 2^64 := g.child.valid
  rw [g.child.top_nat] at room
  have positive := LookupAdvance.outer_pos l
  have same : (advanceLayout l).sp.toNat = l.sp.toNat + (LookupStart.own l).bytes := by
    change (l.sp + BitVec.ofNat 64 (LookupStart.own l).bytes).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have old : (outer l).base.toNat = l.sp.toNat + (Reply.upper l).bytes + l.linkBytes := by
    change (NodesSend.level l + BitVec.ofNat 64 l.linkBytes).toNat = _
    rw [BitVec.toNat_add,g.child.child.level_nat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have new : (outer (advanceLayout l)).base.toNat =
      (outer l).base.toNat + (LookupStart.own l).bytes := by
    change ((advanceLayout l).sp + BitVec.ofNat 64 (Reply.upper l).bytes +
      BitVec.ofNat 64 l.linkBytes).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_add,same,old,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show (Reply.upper l).bytes < 2^64 by omega),
      Nat.mod_eq_of_lt (show l.linkBytes < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · change (advanceLayout l).sp.toNat + (Reply.upper l).bytes + l.linkBytes + (outer l).bytes ≤ _
    rw [same]
    omega
  intro a hit memberQ
  change (outer (advanceLayout l)).base.toNat ≤ a.toNat ∧
    a.toNat < (outer (advanceLayout l)).base.toNat + (outer l).bytes at memberQ
  rw [new] at memberQ
  by_cases below : a.toNat < (outer l).base.toNat + (outer l).bytes
  · exact g.child.child.separate _ (.inl hit) ⟨by omega,below⟩
  apply g.child.separate _ hit
  change (LookupStart.top l).toNat ≤ a.toNat ∧
    a.toNat < (LookupStart.top l).toNat + (LookupStart.own l).bytes
  rw [g.child.top_nat]
  omega

end Discv5.Timers
