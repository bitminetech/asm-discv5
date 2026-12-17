import ImportedProofs.Discv5Timers.Space

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart offset_nat)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {q : Word} {j : Nat}

def peerHead (l : Layout) (j : Nat) := atOffset l.stateArea (2096+448*j) 104
def node (l : Layout) (j : Nat) := entryAt (l.state+2096) 448 j
def request (l : Layout) (j : Nat) := entryAt (l.state+233136) 152 j
def lookup (l : Layout) (j : Nat) := entryAt (l.state+238000) 1848 j

theorem request_base (l : Layout) (j : Nat) : request l j = (record l j).base := by
  change _ = l.state + BitVec.ofNat 64 (233136+152*j)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem node_base (l : Layout) (j : Nat) : node l j = (peerHead l j).base := by
  change _ = l.state + BitVec.ofNat 64 (2096+448*j)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem lookup_base (l : Layout) (k : Fin 4) :
    lookup l k.val = (LookupAdvance.lookupArea (advanceLayout l) k).base := by
  change _ = l.state + BitVec.ofNat 64 (238000+1848*k.val)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem node_live (v : l.Valid d) (small : j < NodeFind.slotCount) : node l j ≠ 0 := by
  change j < 442 at small
  rw [node_base]
  have eq : (peerHead l j).base.toNat = l.state.toNat + (2096+448*j) :=
    offset_nat (r := l.stateArea) (n := 104) v.state.1 (by change 2096+448*j+104 ≤ 245392; omega)
      (by decide)
  intro h
  rw [h] at eq
  simp at eq
  omega

theorem head_inside (v : l.Valid d) (small : j < NodeFind.slotCount) :
    Within (peerHead l j) l.stateArea := by
  change j < 442 at small
  exact offset_within v.state.1 (by change 2096+448*j+104 ≤ 245392; omega) (by decide)

theorem ping_source (v : (pingLayout l).Valid d) (small : j < NodeFind.slotCount) :
    RequestStart.Source (pingLayout l) code (node l j) := by
  rw [node_base]
  have inside := head_inside v small
  change j < 442 at small
  have sep : (peerHead (pingLayout l) j).Disjoint (requestTable (pingLayout l)) :=
    offsets_apart v.state.1 (by omega) (by change 233136+4864 ≤ 245392; decide) (by decide) (by decide)
  exact ⟨inside.1,fun x h => .inr (.inr (.inr (.inl (inside.2 x h)))),
    fun x h y => v.stackState x ⟨y,inside.2 x h⟩,sep⟩

theorem ping_outside (g : Space (pingLayout l) d code) (small : j < NodeFind.slotCount) :
    (⟨node l j,104⟩ : Region).Disjoint (Reply.upper (pingLayout l)) := by
  rw [node_base]
  exact fun x h => (g.frame x h.2).1 ((head_inside g.valid small).2 x h.1)

theorem refresh_source (v : l.Valid d) : LookupStart.Source l (l.state+72) code := by
  have inside : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  refine ⟨inside.1,fun x h => .inl (inside.2 x h),?_⟩
  intro k
  have size : l.stateArea.bytes = 245392 := rfl
  change l.sourceId.Disjoint (LookupAdvance.lookupArea l k)
  exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)

end Discv5.Timers
