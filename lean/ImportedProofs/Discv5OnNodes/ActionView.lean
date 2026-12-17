import ImportedProofs.Discv5OnNodes.Append

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


theorem nextUsed_view {a b : Option EmitFound.Record} (u : Nat)
    (eq : a.map NodesRecord.actionView = b.map NodesRecord.actionView) :
    nextUsed u a = nextUsed u b := by
  cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,
    NodesRecord.actionView,Prod.mk.injEq] at eq
  · rfl
  · contradiction
  · contradiction
  · exact congrArg Action.Reservation.usedAfter eq.1

end Discv5.OnNodes
