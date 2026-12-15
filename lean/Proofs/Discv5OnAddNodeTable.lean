import Proofs.Discv5NodeAddReference
import Reference.Discv5OnAddNode
import Proofs.Discv5OnAddNodeLayout

namespace Discv5.OnAddNode
open Discv5.Baseline
open Discv5.Reference.NodeCount

/-- The table's mathematical slot accessor is total. A native caller need
    only preserve the 442 slots actually present in the routing state. -/
structure TableSame (a b : NodeAdd.Table) : Prop where
  localId : a.localId = b.localId
  address : a.address = b.address
  now : a.now = b.now
  nextRefresh : a.nextRefresh = b.nextRefresh
  policy : a.policy = b.policy
  rows : ∀ i < slots, a.slots i = b.slots i

namespace TableSame
variable {a b : NodeAdd.Table}

private theorem scan_agrees (left right : Nat → Discv5.Reference.NodeCount.Slot) (bucket kind : Address) (n : Nat)
    (equal : ∀ i<n, left i = right i) : scanSlots left bucket kind n = scanSlots right bucket kind n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ,prefix_succ,ih (fun i hi => equal i (by omega))]
    let acc := scanSlots right bucket kind n
    have oldest := prefix_oldest right bucket kind n
    change OldestSpec right bucket kind n acc.oldest at oldest
    change update left bucket kind acc n = update right bucket kind acc n
    unfold update
    dsimp only
    rw [equal n (by omega)]
    split
    · rfl
    · split
      · cases h : acc.oldest with
        | none => rfl
        | some i =>
          have valid : i<n := by rw [h] at oldest; exact oldest.1
          simp only [equal i (by omega)]
      · rfl

theorem counts (eq : TableSame a b) (bucket kind : Address) :
    count (fun i => (a.slots i).countView) bucket kind =
      count (fun i => (b.slots i).countView) bucket kind :=
  scan_agrees _ _ _ _ slots (fun i hi => congrArg NodeAdd.Slot.countView (eq.rows i hi))

theorem choose (eq : TableSame a b) (bucket : Address) (ep : ENREndpoint.Endpoint) :
    NodeAdd.selectFree a bucket ep = NodeAdd.selectFree b bucket ep := by
  unfold NodeAdd.selectFree
  rw [eq.counts bucket 1,eq.counts bucket 2]

theorem ips (eq : TableSame a b) : NodeAdd.ipSlots a = NodeAdd.ipSlots b := by
  apply List.map_congr_left
  intro i hi
  simp only [eq.rows i (List.mem_range.mp hi),NodeAdd.slotAddress,eq.address]

theorem search (eq : TableSame a b) (needle : Nat → BitVec 8) (start n : Nat) (fit : start+n ≤ slots) :
    NodeFind.search (fun i => (a.slots i).findView) needle start n =
      NodeFind.search (fun i => (b.slots i).findView) needle start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [NodeFind.search,NodeFind.search,eq.rows start (by omega),ih (start+1) (by omega)]

theorem route (eq : TableSame a b) (r : NodeAdd.CheckedRecord) :
    NodeAdd.reference a r = NodeAdd.reference b r := by
  have found := eq.search (NodeAdd.idBytes r.id) 0 NodeFind.slotCount (by decide)
  change NodeFind.reference _ _ = NodeFind.reference _ _ at found
  unfold NodeAdd.reference
  rw [found,eq.localId]
  cases NodeAdd.udpProjection r.enr with
  | error => rfl
  | ok pair =>
    obtain ⟨selected,ep⟩ := pair
    cases hit : NodeFind.reference (fun i => (b.slots i).findView) (NodeAdd.idBytes r.id) with
    | none =>
      simp only [NodeAdd.fits,eq.policy,eq.ips,eq.choose]
      rfl
    | some i =>
      have bound := NodeAdd.find_in_range (table := b) (record := r) hit
      simp only [eq.rows i bound,NodeAdd.fits,eq.policy,eq.ips,NodeAdd.slotAddress,eq.address]
      rfl

theorem same_reference (eq : TableSame a b) (dec : Decompress) (ver : Verify) (wire : ByteArray) :
    reference dec ver a wire = reference dec ver b wire := by
  unfold reference
  cases selected dec ver wire with
  | none => rfl
  | some r => simp only [eq.route]

end TableSame
end Discv5.OnAddNode
