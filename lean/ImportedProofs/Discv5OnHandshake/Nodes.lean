import ImportedProofs.Discv5OnHandshake.ProbeStable
import Proofs.Discv5NodeFindReference
import ImportedProofs.Discv5RequestEnd.Loans

namespace Discv5.OnHandshake
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
open Arm64 (Memory)
open SendMessage (Layout Within SameField offset_within offset_nat)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Region)
open PacketEncode (SameBytes)

def nodeTable (l : Layout) : Region := atOffset l.stateArea 2096 (442*448)
def member (l : Layout) (n : Nat) := (atOffset (nodeTable l) (448*n) 448).base
def located (l : Layout) (i : Input) : Word := ((lookup i).map (member l)).getD 0

structure Searchable (l : Layout) (i : Input) (m : Memory) : Prop where
  ptr : m.read64 (l.scratch.base+8) = l.state
  needle : SameField (field m (l.scratch.base+176)) (bytes i.sender)
  peers : ∀ k < NodeFind.slotCount, m.read8 (member l k+104) = (i.table.slots k).findView.marker ∧
    SameField (field m (member l k)) (i.table.slots k).findView.identifier

variable {i : Input} {l : Layout} {d : SendMessage.Input} {j : Nat} {m n : Memory}

theorem node_area (v : l.Valid d) : Within (nodeTable l) l.stateArea :=
  offset_within (off := 2096) (n := 442*448) v.state.1 (by change 2096+442*448 ≤ 245392; decide) (by decide)

theorem node_window (v : l.Valid d) (bound : j < 442) :
    Within ⟨member l j,448⟩ (nodeTable l) ∧ member l j ≠ 0 := by
  have space : 448*j + 448 ≤ (nodeTable l).bytes := by change 448*j+448 ≤ 442*448; omega
  have start := offset_nat v.state.1 (off := 2096) (n := 442*448)
    (by change 2096+442*448 ≤ 245392; decide) (by decide)
  have address := offset_nat (node_area v).1 space (by decide)
  change (nodeTable l).base.toNat = l.state.toNat + 2096 at start
  change (member l j).toNat = (nodeTable l).base.toNat + 448*j at address
  have sub := offset_within (off := 448*j) (n := 448) (node_area v).1 space (by decide)
  refine ⟨sub,?_⟩
  intro h
  rw [h] at address
  change 0 = _ at address
  omega

theorem located_zero (v : l.Valid d) : located l i = 0 ↔ lookup i = none := by
  unfold located
  cases found : lookup i with
  | none => simp
  | some k =>
    simp
    exact (node_window v (table_bound found)).2

theorem search_congr {f : Nat → NodeFind.Slot} {q : Nat → Byte}
    (key : SameField q (bytes i.sender))
    (flags : ∀ a < NodeFind.slotCount, (f a).marker = (i.table.slots a).findView.marker)
    (ids : ∀ a < NodeFind.slotCount, SameField (f a).identifier (i.table.slots a).findView.identifier) :
    NodeFind.reference f q = lookup i := by
  have aux (start n : Nat) (fit : start+n ≤ NodeFind.slotCount) :
      NodeFind.search f q start n =
        NodeFind.search (fun a => (i.table.slots a).findView) (bytes i.sender) start n := by
    induction n generalizing start with
    | zero => rfl
    | succ n ih =>
      have small : start < NodeFind.slotCount := by omega
      have test : NodeFind.qualifies q (f start) =
          NodeFind.qualifies (bytes i.sender) (i.table.slots start).findView := by
        apply Bool.eq_iff_iff.mpr
        rw [NodeFind.qualifies_iff,NodeFind.qualifies_iff,flags _ small]
        exact and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => by
          rw [ids _ small _ hb,key _ hb]
      rw [NodeFind.search,NodeFind.search,test,ih (start+1) (by omega)]
  exact aux 0 _ (Nat.le_refl _)

theorem Searchable.transfer (data : Searchable l i m) (v : l.Valid d)
    (work : SameBytes m n l.scratch) (nodes : SameBytes m n (nodeTable l)) : Searchable l i n := by
  have room := v.room
  refine ⟨(work.word 8 (by omega)).trans data.ptr,
    fun k hk => ((work.slice (off := 176) (len := 32) (by omega)).octet k hk).trans
      (data.needle k hk),?_⟩
  intro k hk
  have slot := nodes.inside (node_window v hk).1
  exact ⟨(slot.octet 104 (by change 104 < 448; decide)).trans (data.peers k hk).1,
    fun j hj => (slot.octet j (by change j < 448; omega)).trans ((data.peers k hk).2 j hj)⟩

theorem Searchable.after_probe (data : Searchable l i m) (v : l.Valid d)
    (run : OnMessagePacket.ScanFrame l m n) : Searchable l i n :=
  data.transfer v (run.scratch v) ((tables_unchanged v run).slice (off := 2096) (len := 442*448)
    (by change 2096+442*448 ≤ 228784; decide))

end Discv5.OnHandshake
