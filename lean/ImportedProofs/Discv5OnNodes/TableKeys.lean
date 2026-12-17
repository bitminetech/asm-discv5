import ImportedProofs.Discv5OnNodes.Fold
import ImportedProofs.Discv5OnNodes.Key

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open NodeAdd (Table)
open OnAddNode (TableSame)
open Reference.NodeCount (slots)

structure Members (a b : NodeAdd.Table) : Prop where
  marker : ∀ j < NodeFind.slotCount, (a.slots j).marker = (b.slots j).marker
  id : ∀ j < NodeFind.slotCount, (a.slots j).marker ≠ 0#8 → (a.slots j).id = (b.slots j).id

def slotKey (s : NodeAdd.Slot) := { s with id := if s.marker = 0#8 then 0 else s.id }

def tableKeys (a : Table) := { a with slots := fun j => slotKey (a.slots j) }

def RoutingAgreement (a b : Table) := TableSame (tableKeys a) (tableKeys b)

variable {a b c : Table} {x y : NodeAdd.Slot}

theorem slot_identifier (h : slotKey x = slotKey y) (used : x.marker ≠ 0#8) :
    x.id = y.id := by
  have marker : x.marker = y.marker := by
    have eq := congrArg NodeAdd.Slot.marker h
    exact eq
  have id := congrArg NodeAdd.Slot.id h
  simpa only [slotKey,← marker,if_neg used] using id

theorem RoutingAgreement.members (h : RoutingAgreement a b) : Members a b :=
  ⟨fun j fit => show ((tableKeys a).slots j).marker = ((tableKeys b).slots j).marker from congrArg NodeAdd.Slot.marker (h.rows j fit),
    fun j fit => slot_identifier (x := a.slots j) (y := b.slots j) (h.rows j fit)⟩

theorem RoutingAgreement.symm (h : RoutingAgreement a b) : RoutingAgreement b a :=
  ⟨h.localId.symm,h.address.symm,h.now.symm,h.nextRefresh.symm,h.policy.symm,
    fun j fit => (h.rows j fit).symm⟩

theorem RoutingAgreement.trans (h : RoutingAgreement a b) (k : RoutingAgreement b c) :
    RoutingAgreement a c :=
  ⟨h.localId.trans k.localId,h.address.trans k.address,h.now.trans k.now,
    h.nextRefresh.trans k.nextRefresh,h.policy.trans k.policy,
    fun j fit => (h.rows j fit).trans (k.rows j fit)⟩

theorem routing_agreement (h : TableSame a b) : RoutingAgreement a b :=
  ⟨h.localId,h.address,h.now,h.nextRefresh,h.policy,fun j fit => congrArg slotKey (h.rows j fit)⟩

theorem mask_find (a : Table) (id : NodeAdd.NodeId) :
    NodeFind.reference (fun i => (a.slots i).findView) (NodeAdd.idBytes id) =
      NodeFind.reference (fun i => ((tableKeys a).slots i).findView) (NodeAdd.idBytes id) := by
  have test (s : NodeAdd.Slot) : NodeFind.qualifies (NodeAdd.idBytes id) s.findView =
      NodeFind.qualifies (NodeAdd.idBytes id) (slotKey s).findView := by
    by_cases empty : s.marker = 0#8
    · simp [slotKey,NodeFind.qualifies,NodeAdd.Slot.findView,empty]
    · rw [slotKey,if_neg empty]
  unfold NodeFind.reference
  generalize NodeFind.slotCount = n
  generalize 0 = start
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [NodeFind.search,NodeFind.search,ih]
    exact congrArg (fun flag : Bool => if flag then some start else
      NodeFind.search (fun i => ((tableKeys a).slots i).findView) (NodeAdd.idBytes id)
        (start+1) n) (test _)

theorem mask_route (a : Table) (r : NodeAdd.CheckedRecord) :
    NodeAdd.reference a r = NodeAdd.reference (tableKeys a) r := by
  unfold NodeAdd.reference
  rw [mask_find]
  rfl

theorem RoutingAgreement.route (h : RoutingAgreement a b) (r : NodeAdd.CheckedRecord) :
    NodeAdd.reference a r = NodeAdd.reference b r :=
  (mask_route a r).trans ((OnAddNode.TableSame.route h r).trans (mask_route b r).symm)

end Discv5.OnNodes
