import ImportedProofs.Discv5OnNodes.TableKeys

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open NodeAdd (Table CheckedRecord Decision refreshTime)
variable {a b : Table}

/-- The routing fields written by NodeAdd. Neither raw record bytes nor
    alignment padding occur in the slot used for the next decision. -/
def revise (a : Table) (r : CheckedRecord) (decision : Decision) : Table :=
  { a with
    nextRefresh := match decision with
      | .install .. => refreshTime a
      | _ => a.nextRefresh
    slots := fun j =>
      match decision with
      | .install k marker bucket ep =>
        if j = k then ⟨r.id,marker,bucket,BitVec.ofNat 64 r.enr.seq.toNat,a.now,ep⟩
        else a.slots j
      | .refresh k ep =>
        if j = k then { a.slots j with id := r.id, endpoint := ep, sequence := BitVec.ofNat 64 r.enr.seq.toNat }
        else a.slots j
      | _ => a.slots j }

theorem RoutingAgreement.revise (h : RoutingAgreement a b)
    (r : CheckedRecord) (decision : Decision) :
    RoutingAgreement (OnNodes.revise a r decision) (OnNodes.revise b r decision) := by
  have clock : a.now = b.now := h.now
  have timer : a.nextRefresh = b.nextRefresh := h.nextRefresh
  refine ⟨h.localId,h.address,h.now,?_,h.policy,?_⟩
  · change (OnNodes.revise a r decision).nextRefresh = (OnNodes.revise b r decision).nextRefresh
    cases decision <;> simp only [OnNodes.revise,refreshTime,timer,clock]
  intro j fit
  have old : slotKey (a.slots j) = slotKey (b.slots j) := h.rows _ fit
  change slotKey ((OnNodes.revise a r decision).slots j) =
    slotKey ((OnNodes.revise b r decision).slots j)
  cases decision with
  | «omit» | retain => exact old
  | install k marker bucket ep =>
    by_cases hit : j = k
    · simp only [OnNodes.revise,hit,if_true,clock]
    · simpa only [OnNodes.revise,if_neg hit] using old
  | refresh k ep =>
    by_cases hit : j = k
    · subst k
      have first := congrArg NodeAdd.Slot.marker old
      have second := congrArg NodeAdd.Slot.bucket old
      have third := congrArg NodeAdd.Slot.added old
      simp only [OnNodes.revise,if_true,slotKey] at first second third ⊢
      rw [first,second,third]
    · simpa only [OnNodes.revise,if_neg hit] using old

def applyRecord (a : Table) (r : CheckedRecord) :=
  revise a r (NodeAdd.reference a r)

theorem RoutingAgreement.apply_record (h : RoutingAgreement a b) (r : CheckedRecord) :
    RoutingAgreement (applyRecord a r) (applyRecord b r) := by
  rw [applyRecord,applyRecord,h.route]
  exact h.revise r _

end Discv5.OnNodes
