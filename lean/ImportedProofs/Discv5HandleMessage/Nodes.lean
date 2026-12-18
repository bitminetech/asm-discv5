import ImportedProofs.Discv5HandleMessage.Nested

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open OnNodes (visitLayout entries entries_iff Sources BoundedRow)
variable {i : OnNodes.Input}

theorem start_index (xs : List Item) : OnNodes.start (table xs) = index xs 2 + 1 := by
  rw [index,children_sum]; rfl

namespace Table
variable (h : Table l m rs body)
include h

theorem entries_widths (root : itemAt rs body 0 = .list xs)
    {ys : List Item} (ok : entries (table xs) = some ys) :
    EncodedTail (OnPong.counts l (table xs) m) (OnNodes.start (table xs))
      (ys.map subtreeRecords) := by
  obtain ⟨inside,value⟩ := locate_first h.well root (k := 2) (entries_iff.mp ok)
  obtain ⟨_,rfl,part⟩ := nested h.well inside value
  rw [start_index,children,childrenOf]
  exact widths h.well part _ (fun _ hj => h.count hj)

theorem nodes_child (root : itemAt rs body 0 = .list xs)
    (hit : OnNodes.Child (table xs) j x) : j < rs.size ∧ itemAt rs body j = x := by
  obtain ⟨before,after,ok,rfl⟩ := hit
  obtain ⟨inside,value⟩ := locate_first h.well root (k := 2) (entries_iff.mp ok)
  have atPos : (before ++ x::after)[before.length]? = some x := by simp
  have result := locate h.well inside value atPos
  rw [List.take_left] at result
  rw [start_index]
  exact result

theorem nodes (root : itemAt rs body 0 = .list xs) (queryEq : i.query = table xs)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (request : (m.read8 ((RequestDispatch.record l (OnNodes.indexOf i)).base+136)).toNat ≤ 3)
    (limit : BoundedRow l i m) : Sources l i m := by
  refine ⟨request,limit,?_,?_⟩
  · intro j x hit
    rw [queryEq] at hit
    obtain ⟨inside,atItem⟩ := h.nodes_child root hit
    exact h.descriptor (visitLayout l i j x) inside atItem.symm
      (by rw [OnNodes.item_addr,queryEq]; rfl) rfl rfl (message_geometry h.small parsed j inside)
  · intro j x hit
    rw [queryEq] at hit ⊢
    obtain ⟨inside,atItem⟩ := h.nodes_child root hit
    rw [← atItem,span h.well j inside]
    exact h.count inside

end Table
end Discv5.HandleMessage
