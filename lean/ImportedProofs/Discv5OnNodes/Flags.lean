import ImportedProofs.Discv5OnNodes.Release

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open PacketEncode (SameBytes)
open LookupAdvance (lookupArea lookup_inside)
open OnAddNode (window_base)
open SendMessage (offset_nat offset_within)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {x : Item} {j : Nat}

theorem Routing.ending (h : Routing l i m) (sel : Selected i) : EndingAt l i m := by
  have slot := h.details _ sel.index
  refine ⟨slot.purpose,slot.index,sel.lookup_bound h,?_⟩
  intro active
  have idx : (rowIndex i).val = (chosen i).index.toNat :=
    Nat.mod_eq_of_lt (sel.lookup_bound h active)
  exact (h.flags (rowIndex i)).trans (congrArg i.active idx)

theorem Stable.flag (h : Stable (visitLayout l i j x) m n)
    (v : l.Valid d) (layout : (visitLayout l i j x).Valid) (k : Fin 4) :
    n.read64 ((lookupArea l k).base+32) = m.read64 ((lookupArea l k).base+32) := by
  let r := visitLayout l i j x
  let row := lookupArea l k
  have inside := lookup_inside v k
  have size : row.bytes = 1848 := rfl
  have fit : 32+8 ≤ row.bytes := by omega
  have part := offset_within inside.1 (off := 32) (n := 8) fit (by decide)
  have same : SameBytes m n (atOffset row 32 8) := by
    refine ⟨part.1,?_⟩
    intro a hit
    apply h
    apply state_safe layout (inside.2 a (part.2 a hit))
    have start : row.base.toNat = r.state.toNat + (238000+1848*k.val) :=
      offset_nat v.state.1 (off := 238000+1848*k.val) (n := 1848)
        (by change 238000+1848*k.val+1848 ≤ 245392;omega) (by decide)
    rw [Crypto.Baseline.Region.Contains,offset_nat inside.1 fit (by decide)] at hit
    change row.base.toNat+32 ≤ a.toNat ∧ a.toNat < row.base.toNat+32+8 at hit
    rintro (timer | table | ⟨idx,selected,write⟩)
    · have eq : (OnAddNode.window r.state 168 8).base.toNat = r.state.toNat + 168 :=
        window_base layout.stateValid (by change 168 < 245392;decide : 168 < r.stateRegion.size)
      have high : a.toNat < (OnAddNode.window r.state 168 8).base.toNat + 8 := timer.2
      omega
    · have eq : r.table.base.toNat = r.state.toNat + 2096 :=
        window_base layout.stateValid (by change 2096 < 245392;decide : 2096 < r.stateRegion.size)
      have high : a.toNat < r.table.base.toNat + 198016 := table.2
      omega
    · obtain ⟨sub,base,addr,_⟩ := NodesRecord.Layout.lookup_bounds layout selected
      have pos : r.lookup.toNat = r.state.toNat + (238000 + 1848*idx) := addr
      have valid : (⟨r.lookup,1848⟩ : Discv5.Baseline.Region).Valid := by
        rw [← base];exact sub.1
      rcases write with found | peers
      · have b : r.found.base.toNat = r.lookup.toNat+40 :=
          window_base valid (by change 40 < 1848;decide)
        have f : r.found.base.toNat ≤ a.toNat ∧ a.toNat < r.found.base.toNat+8 := found
        omega
      · have b : r.candidates.base.toNat = r.lookup.toNat+48 :=
          window_base valid (by change 48 < 1848;decide)
        have f : r.candidates.base.toNat ≤ a.toNat ∧ a.toNat < r.candidates.base.toNat+1800 := peers
        omega
  exact same.first (by change 8 ≤ 8;decide)

end Discv5.OnNodes
