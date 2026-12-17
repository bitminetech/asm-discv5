import ImportedProofs.Discv5OnFindNode.ResultPath
import ImportedProofs.Discv5OnFindNode.ParsePath

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def replyOps (i : Input) : List Op :=
  match accepted i.query with
  | none => []
  | some ds => .body .beginSelect :: (processOps i 0 [] ds ++ [.measure,.send])

def route (i : Input) : List Op :=
  .body .enter :: .field :: (fieldOps i.query ++ replyOps i ++ [.body .leave])

theorem reply_path (i : Input) :
    Path (Edge i) (afterRead (accepted i.query)) (replyOps i) .leave := by
  unfold replyOps
  cases hit : accepted i.query with
  | none => exact .nil _
  | some ds =>
    apply Path.cons (.beginSelect ds)
    have chosen := process_path i ds [] ds [] rfl (by decide) (by
      rw [selected_eq,hit]
      rfl)
    exact chosen.append (.cons .measure (.single .send))

theorem program_path {l : Layout} {i : Input} (ok : WellFormed l i) :
    Path (Edge i) .entry (route i) .returned :=
  .cons .enter (.cons .field (((field_path ok).append (reply_path i)).append (.single .leave)))

theorem accepted_valid {q : Query} {ds : List Nat} (hit : accepted q = some ds) : Valid ds := by
  unfold accepted at hit
  cases fields : descriptors q with
  | none => simp [fields] at hit
  | some xs =>
    rw [fields] at hit
    exact collect_valid (xs := xs) empty_valid hit

theorem reply_bound (i : Input) : (replyOps i).length ≤ 49588 := by
  unfold replyOps
  cases hit : accepted i.query with
  | none => exact Nat.zero_le _
  | some ds =>
    have len := (accepted_valid hit).size
    have cost := process_bound i 0 [] ds
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega

/-- Each operation is one finite caller segment or one call with a
    finite caller prefix. The per-target cost proof charges the nested
    execution of every call separately. -/
theorem route_bound (i : Input) (valid : (shape i.query).Valid) :
    (route i).length ≤ 119995 := by
  have parse := field_bound _ valid
  have reply := reply_bound i
  simp only [route,List.length_cons,List.length_append,List.length_nil]
  omega

theorem reject_route (i : Input) (bad : selected i = none) : replyOps i = [] := by
  rw [selected_eq] at bad
  unfold replyOps
  cases hit : accepted i.query with
  | none => rfl
  | some ds => simp [hit] at bad

end Discv5.OnFindNode
