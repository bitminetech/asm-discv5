import ImportedProofs.Discv5OnNodes.TableFrame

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
variable {l : Layout} {i : Input} {d d' : SendMessage.Input} {m n t w : Memory}
  {code : Word → Prop} {r s a b : Reader}

theorem RoutingAgreement.initial_id (same : RoutingAgreement (a.table l.scratch.base)
    (b.table l.scratch.base)) (one : Supplied l i d m) (two : Supplied l i d' t)
    (v : Views a m) (v' : Views b t) :
    a.node (l.state+72#64) = b.node (l.state+72#64) := by
  rw [← v.self_eq one.data,← v'.self_eq two.data]
  exact same.localId

theorem Counted.check_state (left : Counted l i d code m r n)
    (right : Counted l i d' code t s w)
    (v : Views a m) (v' : Views b t)
    (src : Selected i → Sources l i m) (dst : Selected i → Sources l i t)
    (same : RoutingAgreement (a.table l.scratch.base) (b.table l.scratch.base))
    (dist : distances m (requestPtr l i) = distances t (requestPtr l i)) :
    CheckState l i d d' r s n w := by
  obtain ⟨p,u,first,one⟩ := left.slots
  obtain ⟨q,z,second,two⟩ := right.slots
  have req := first.same_request second v v' dist
  have fa := first.choose_spec.2.2.routing a v (src first.choose_spec.1.selected)
  have fb := second.choose_spec.2.2.routing b v' (dst second.choose_spec.1.selected)
  rw [req] at fa
  have routing := fa.trans ((same.before _ _ _).trans fb.symm)
  exact Members.check left right (routing.members.transfer one two)

end Discv5.OnNodes
