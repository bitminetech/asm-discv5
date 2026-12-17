import ImportedProofs.Discv5OnNodes.TableEdit

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open NodeAdd (Table CheckedRecord Decision)
open NodesRecord (Request admitted recordWire Descriptor)
open ENRDecode (decompressKey verifySignature)

def decision (i : NodesRecord.Input) (x : Item) :=
  (NodesRecord.reference decompressKey verifySignature i x).routing

def routeInput (a : Table) (q : Request) : NodesRecord.Input := ⟨a,q,none,0,0⟩

variable {a b : Table} {q : Request} {i k : NodesRecord.Input}

theorem accepted_decision (i : NodesRecord.Input) (r : CheckedRecord)
    (ep : ENREndpoint.Endpoint) :
    (NodesRecord.accepted i r ep).routing = NodeAdd.reference i.table r := by
  unfold NodesRecord.accepted
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem RoutingAgreement.decision_eq (h : RoutingAgreement i.table k.table)
    (req : i.request = k.request) (x : Item) : decision i x = decision k x := by
  have same (id ep) : admitted i id ep = admitted k id ep := by
    have eq : i.table.localId = k.table.localId := h.localId
    rw [admitted,admitted,req,eq]
  unfold decision NodesRecord.reference
  split
  · rfl
  · split
    · rfl
    · unfold NodesRecord.checked
      split
      · dsimp only
        rw [same]
        split
        · rw [accepted_decision,accepted_decision,h.route]
        · rfl
      · rfl

def delivery (x : Item) : Option CheckedRecord := do
  let wire ← recordWire x
  let r ← OnAddNode.selected decompressKey verifySignature wire
  if size : r.publicKey.size = 33 then some (OnAddNode.routed wire r size) else none

def applyItem (q : Request) (a : Table) (x : Item) :=
  match delivery x with
  | none => a
  | some r => revise a r (decision (routeInput a q) x)

theorem decision_canonical (i : NodesRecord.Input) (x : Item) :
    decision (routeInput i.table i.request) x = decision i x :=
  RoutingAgreement.decision_eq
    (i := routeInput i.table i.request) (k := i)
    (routing_agreement ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩) rfl x

theorem delivery_ok {l : NodesRecord.Layout} {d : Descriptor l} {r : ENRDecode.CheckedRecord}
    (ok : OnAddNode.selected decompressKey verifySignature d.wire = some r) :
    delivery l.descriptor = some (OnAddNode.routed d.wire r (NodesRecord.accepted_key ok)) := by
  have wire : recordWire l.descriptor = some d.wire := by rw [d.descriptor]; exact d.view.wire
  simp only [delivery,wire,Option.bind_eq_bind,Option.bind_some,ok,dif_pos (NodesRecord.accepted_key ok)]

theorem apply_ignored {x : Item} (h : decision i x = .omit) :
    applyItem i.request i.table x = i.table := by
  unfold applyItem
  rw [decision_canonical,h]
  split <;> rfl

theorem RoutingAgreement.apply_item (h : RoutingAgreement a b) (q : Request) (x : Item) :
    RoutingAgreement (applyItem q a x) (applyItem q b x) := by
  have eq := RoutingAgreement.decision_eq (i := routeInput a q) (k := routeInput b q) h rfl x
  unfold applyItem
  rw [eq]
  split
  · exact h
  · exact h.revise _ _

def tableBefore (a : Table) (q : Request) (query : Query) (j : Nat) :=
  (prefixItems query j).foldl (applyItem q) a

theorem RoutingAgreement.before (h : RoutingAgreement a b) (q : Request) (query : Query) (j : Nat) :
    RoutingAgreement (tableBefore a q query j) (tableBefore b q query j) := by
  unfold tableBefore
  generalize prefixItems query j = xs
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.apply_item q x)

end Discv5.OnNodes
