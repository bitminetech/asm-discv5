import Proofs.Discv5NodesRecordPublicRow
import ImportedProofs.Discv5OnNodes.Progress

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader)
open NodesRecord (inputAt Request)
open Arm64 (Memory)
variable {l : Layout} {i : Input} {m n : Memory} {a b r s : Reader}
  {d d' : SendMessage.Input} {j : Nat} {x : Item}
  {q q' : Request}

theorem RecordAgreement.bridge {a b p q : NodesRecord.Input}
    (one : RecordAgreement a p) (two : RecordAgreement b q) (origin : RecordAgreement p q) :
    RecordAgreement a b :=
  ⟨one.localId.trans (origin.localId.trans two.localId.symm),
    one.request.trans (origin.request.trans two.request.symm),
    one.rows.trans (origin.rows.trans two.rows.symm),
    one.capacity.trans (origin.capacity.trans two.capacity.symm),
    one.used.trans (origin.used.trans two.used.symm)⟩

theorem RecordAgreement.row
    (h : RecordAgreement (inputAt (visitLayout l i j x) r q) (inputAt (visitLayout l i j x) s q'))
    (k : Nat) (pick : selected i = some k) :
    NodesRecord.RowPublic (visitLayout l i j x) r s := by
  have eq : (activeRow r l i).map lookupKeys = (activeRow s l i).map lookupKeys := h.rows
  simp only [activeRow,pick,Option.map_some,Option.some.injEq] at eq
  have ids := congrArg (fun z => z.2.map Prod.fst) eq
  have keys : (NodesRecord.lookupAt r (lookupAddr l i)).active.map (fun c => c.peer.id) =
      (NodesRecord.lookupAt s (lookupAddr l i)).active.map (fun c => c.peer.id) := by
    simpa only [lookupKeys,List.map_map,Function.comp_def,LookupAdvance.scanKey] using ids
  rw [NodesRecord.RowPublic,lookup_addr,NodesRecord.rowKeys,NodesRecord.rowKeys,keys]
  exact congrArg (fun z => (z,(NodesRecord.lookupAt s (lookupAddr l i)).active.map (fun c => c.peer.id)))
    (congrArg Prod.fst eq)

theorem seed_agree (one : Supplied l i d m) (two : Supplied l i d' n)
    (v : Views a m) (w : Views b n)
    (id : a.node (l.state+72#64) = b.node (l.state+72#64))
    (req : sought a m l i = sought b n l i)
    (rows : (activeRow a l i).map lookupKeys = (activeRow b l i).map lookupKeys)
    (used : d.used = d'.used) :
    RecordAgreement (seed l i a m) (seed l i b n) :=
  ⟨(v.self_eq one.data).trans (id.trans (w.self_eq two.data).symm),req,rows,rfl,
    (v.used one.valid one.data i 0 (.list [])).trans
      (used.trans (w.used two.valid two.data i 0 (.list [])).symm)⟩

end Discv5.OnNodes
