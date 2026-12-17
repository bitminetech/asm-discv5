import ImportedProofs.Discv5OnNodes.FinalKeys

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader)
open Arm64 (Memory)

structure Members (a b : NodeAdd.Table) : Prop where
  marker : ∀ j < NodeFind.slotCount, (a.slots j).marker = (b.slots j).marker
  id : ∀ j < NodeFind.slotCount, (a.slots j).marker ≠ 0#8 → (a.slots j).id = (b.slots j).id

variable {l : Layout} {d d' : SendMessage.Input} {i : Input} {r s : Reader}
    {m n t w : Memory} {code : Word → Prop} {j : Nat}

def member (l : Layout) (m : Memory) (j : Nat) :=
  memberAt m (Reference.NodeRemove.slotAddress (l.state+2096) (j % NodeFind.slotCount))

theorem Pending.member_marker (h : Pending l i d code r n) (fit : j < NodeFind.slotCount) :
    (member l n j).marker = ((r.table l.scratch.base).slots j).marker := by
  have ptr : r.word (l.scratch.base+8#64) = l.state := (h.views.word _).trans h.core.state
  simp only [member,memberAt,Nat.mod_eq_of_lt fit,Reader.table,Reader.slot,ptr,h.views.byte]
  rfl

theorem Pending.member_id (h : Pending l i d code r n) (fit : j < NodeFind.slotCount)
    (k : Nat) (bound : k < 32) :
    (member l n j).identifier k =
      NodeAdd.idBytes ((r.table l.scratch.base).slots j).id k := by
  have ptr : r.word (l.scratch.base+8#64) = l.state := (h.views.word _).trans h.core.state
  simp only [member,memberAt,Nat.mod_eq_of_lt fit,Reader.table,Reader.slot,ptr,
    if_pos bound,r.network _ _ bound,h.views.byte]
  rfl

theorem Members.check (left : Counted l i d code m r n)
    (right : Counted l i d' code t s w)
    (same : Members (r.table l.scratch.base) (s.table l.scratch.base)) :
    CheckState l i d d' r s n w := by
  have a := left.1.choose_spec.1
  have b := right.1.choose_spec.1
  have markers (j : Nat) (fit : j < NodeFind.slotCount) :
      (member l n j).marker = (member l w j).marker :=
    (a.member_marker fit).trans ((same.marker j fit).trans (b.member_marker fit).symm)
  refine ⟨?_,fun _ j fit => congrArg (fun x => x != 0#8) (markers j fit)⟩
  intro _
  have ids (j : Nat) (fit : j < NodeFind.slotCount) (occupied : (member l n j).marker ≠ 0#8) :
      (member l n j).identifier = (member l w j).identifier := by
    rw [a.member_marker fit] at occupied
    funext k
    by_cases bound : k < 32
    · rw [a.member_id fit k bound,b.member_id fit k bound,same.id j fit occupied]
    · simp only [member,memberAt,if_neg bound]
  have id : (closing l i d r n).id = (closing l i d' s w).id :=
    funext fun k => (left.id k).trans (right.id k).symm
  rw [RequestEnd.peer,RequestEnd.peer,id]
  generalize (closing l i d' s w).id = needle
  suffices search : ∀ start count, start + count ≤ NodeFind.slotCount →
      NodeFind.search (fun j => (member l n j).slot) needle start count =
      NodeFind.search (fun j => (member l w j).slot) needle start count from
    search 0 _ (by exact Nat.zero_add _ |>.le)
  intro start count
  induction count generalizing start with
  | zero => intro _; rfl
  | succ k ih =>
    intro fit
    have lt : start < NodeFind.slotCount := by omega
    have hit : NodeFind.qualifies needle (member l n start).slot =
        NodeFind.qualifies needle (member l w start).slot := by
      by_cases occupied : (member l n start).marker ≠ 0#8
      · simp only [NodeFind.qualifies,RequestEnd.Peer.slot,markers start lt,ids start lt occupied]
      · simp [NodeFind.qualifies,RequestEnd.Peer.slot,← markers start lt,not_not.mp occupied]
    rw [NodeFind.search,NodeFind.search,hit,ih _ (by omega)]

end Discv5.OnNodes
