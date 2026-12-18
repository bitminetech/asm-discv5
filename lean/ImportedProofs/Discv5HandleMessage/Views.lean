import ImportedProofs.Discv5HandleMessage.Payload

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

theorem nested (wf : WellFormed rs body) (hj : j < rs.size)
    (root : itemAt rs body j = .list xs) :
    (recordAt rs j).kind = .list ∧ children rs body j = xs ∧
      Partition rs (j+1) (j+(recordAt rs j).items) := by
  have shape := (wf.record j hj).2.2
  cases hk : (recordAt rs j).kind with
  | list =>
    rw [fields hj hk] at root
    exact ⟨rfl,Item.list.inj root,by simpa only [hk] using shape⟩
  | bytes => rw [itemAt.eq_def,dif_pos hj] at root; simp [hk] at root

def index (xs : List Item) (k : Nat) := 1 + childrenRecords (xs.take k)

theorem locate (wf : WellFormed rs body) (hj : j < rs.size)
    (root : itemAt rs body j = .list xs) {k : Nat} (hit : xs[k]? = some x) :
    j+1+childrenRecords (xs.take k) < rs.size ∧
    itemAt rs body (j+1+childrenRecords (xs.take k)) = x := by
  obtain ⟨_,rfl,part⟩ := nested wf hj root
  rw [children_sum]
  exact child_at wf part hit

theorem locate_first (wf : WellFormed rs body)
    (root : itemAt rs body 0 = .list xs) {k : Nat} (hit : xs[k]? = some x) :
    index xs k < rs.size ∧ itemAt rs body (index xs k) = x :=
  locate wf wf.nonempty root hit

def query (xs : List Item) : OnFindNode.Query := ⟨24,xs⟩

theorem args {ys : List Item} (ok : OnFindNode.operands (query xs) = some ys) :
    xs[1]? = some (.list ys) := by
  unfold OnFindNode.operands query at ok
  change (match (xs[1]? : Option Item) with | some (.list ts) => some ts | _ => none) = some ys at ok
  split at ok
  · next e => rw [e,Option.some.inj ok]
  · contradiction

theorem one (xs : List Item) : OnFindNode.first (query xs) = index xs 1 := by
  rw [index,children_sum]; rfl

namespace Table
variable (h : Table l m rs body)
include h

theorem pong (root : itemAt rs body 0 = .list xs) :
    OnPong.Decoded m l (table xs) := by
  obtain ⟨hk,eq,_⟩ := nested h.well h.well.nonempty root
  have d : OnPing.Table.Decoded m l ⟨24,xs⟩ := eq ▸ h.layout hk
  refine ⟨d.valid,d.offset,d.low,d.aligned,d.fits,d.capacity,d.count,d.list,d.root,d.widths,?_⟩
  intro r x hit
  obtain ⟨inside,atItem⟩ := locate_first h.well root (k := r.toNat) hit
  rw [OnPong.field_hit l hit]
  have pos : OnPong.first (table xs) r = index xs r.toNat := by
    rw [index,children_sum]; rfl
  rw [pos,← atItem]
  exact h.describe inside

theorem find_child (root : itemAt rs body 0 = .list xs)
    (hit : OnFindNode.Child (query xs) j x) :
    j < rs.size ∧ itemAt rs body j = x := by
  obtain ⟨before,after,ok,rfl⟩ := hit
  obtain ⟨inside,yes⟩ := locate_first h.well root (args ok)
  have first : (before ++ x::after)[before.length]? = some x := by simp
  have result := locate h.well inside yes first
  rw [List.take_left] at result
  rw [one]
  exact result

theorem find (root : itemAt rs body 0 = .list xs) :
    OnFindNode.Decoded m l (query xs) := by
  have d := h.pong root
  refine ⟨d.valid,d.offset,d.low,d.aligned,d.fits,d.capacity,d.count,d.list,d.root,d.widths,?_,?_,?_⟩
  · intro x hit
    have info := (d.child 1 x hit).2.kind
    cases x <;> exact info
  · intro ys ok
    obtain ⟨inside,yes⟩ := locate_first h.well root (args ok)
    have count := h.count inside
    rw [← span h.well _ inside,yes,subtreeRecords] at count
    rw [one]
    exact count
  · intro j x hit
    obtain ⟨inside,yes⟩ := h.find_child root hit
    have count := h.count inside
    rw [← span h.well _ inside,yes] at count
    have detail := (h.describe inside).2
    rw [yes] at detail
    refine ⟨count,?_,?_,?_,?_⟩
    · cases x <;> exact detail.kind
    · intro b; cases x <;> exact detail.size b
    · intro s; exact detail.extent ⟨s.1,Nat.le_trans s.2.1 (by decide),s.2.2⟩
    · intro s
      have eq := detail.bytes ⟨s.1,Nat.le_trans s.2.1 (by decide),s.2.2⟩
      cases x <;> exact eq

end Table
end Discv5.HandleMessage
