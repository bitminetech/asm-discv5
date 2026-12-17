import ImportedProofs.Discv5OnNodes.RouteBounds

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Discv5.Baseline
open OnAddNode (Reader window_base)
open NodeAdd (Table Decision CheckedRecord)
open Reference.NodeCount (slots slotAddress)

variable {l : NodesRecord.Layout} {m n : Reader} {a : Table} {x : Decision}

def idleDecision (x : Decision) := x = .omit ∨ ∃ j, x = .retain j

def OffSlot (l : NodesRecord.Layout) (m n : Reader) (j : Nat) :=
  ∀ p, l.table.Contains p → ¬ (nativeSlot l j).Contains p → m.byte p = n.byte p

structure Untouched (l : NodesRecord.Layout) (m n : Reader) (x : Decision) : Prop where
  idle : idleDecision x →
    ∀ p, l.table.Contains p ∨ (timer l).Contains p → m.byte p = n.byte p
  install : ∀ j marker bucket ep, x = .install j marker bucket ep → OffSlot l m n j
  refresh : ∀ j ep, x = .refresh j ep → OffSlot l m n j

theorem timer_header (v : l.Valid) {p : Address} (inside : (timer l).Contains p) :
    l.header.Contains p := by
  have base : (timer l).base.toNat = l.state.toNat + 168 :=
    window_base v.stateValid (show 168 < l.stateRegion.size by change 168 < 245392;decide)
  rw [Region.Contains,base] at inside
  change _ ∧ p.toNat < l.state.toNat + 168 + 8 at inside
  change l.state.toNat ≤ _ ∧ _ < l.state.toNat + 2096
  omega

theorem read_window {area : Region} (v : area.Valid) (k : Nat) (fit : k < area.size) :
    area.Contains (area.base+BitVec.ofNat 64 k) := by
  rw [Region.Contains,window_base v fit]
  omega

theorem Untouched.idle_effect (h : Untouched l m n x)
    (v : l.Valid) (init : Updates l n a) (idle : idleDecision x) : Updates l m a := by
  constructor
  · apply Eq.trans _ init.timer
    apply Reader.Same.word
    intro k fit
    have valid : (timer l).Valid :=
      (OnAddNode.window_inside v.stateValid (off := 168) (n := 8)
        (by change 168 < 245392;decide) (by change 168+8 ≤ 245392;decide)).1
    exact h.idle idle _ (.inr (read_window valid k fit))
  intro j fit
  apply Eq.trans _ (init.slot j fit)
  apply Reader.Same.slot
  intro k bound
  exact h.idle idle _ (.inl (slot_in_table v fit (read_window (native_slot_valid v fit) k bound)))

theorem OffSlot.other {j k : Nat} (h : OffSlot l m n k)
    (v : l.Valid) (init : Updates l n a)
    (fit : j < slots) (bound : k < slots) (ne : j ≠ k) :
    m.slot (slotAddress (l.state+2096#64) j) = a.slots j := by
  apply Eq.trans _ (init.slot j fit)
  apply Reader.Same.slot
  intro i pos
  have hit := read_window (native_slot_valid v fit) i pos
  exact h _ (slot_in_table v fit hit) (slot_disjoint v fit bound ne hit)

end Discv5.OnNodes
