import ImportedProofs.Discv5OnNodes.Route
import ImportedProofs.Discv5OnNodes.Result

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)

inductive Action where
  | consider (area : NodesRecord.Layout)
  | close

def plannedLayout (l : Layout) (query : Query) (plan : Plan) (v : Visit) : NodesRecord.Layout :=
  ⟨machine l,native l.scratch,native l.actions,l.state,entrySP l,plan.request,plan.lookup,
    v.item,query.offset.toNat + 32*v.index,1280⟩

def schedule (l : Layout) (query : Query) : Option Plan → List Action
  | none => []
  | some plan =>
    plan.records.map (fun v => .consider (plannedLayout l query plan v)) ++
    (if plan.result.extend.isSome then [] else [.close])

def Op.action (l : Layout) (i : Input) : Op → Option Action
  | .visit j x => some (.consider (visitLayout l i j x))
  | .retire => some .close
  | _ => none

variable {l : Layout} {i : Input} {d : SendMessage.Input}
  {code : Word → Prop} {m n : Memory}

theorem walk_order (l : Layout) (i : Input) (vs : List Visit) :
    (vs.flatMap consume).filterMap (Op.action l i) =
      vs.map (fun v => Action.consider (visitLayout l i v.index v.item)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih]
    rfl

theorem accepted_order (l : Layout) (sel : Selected i) :
    (selectOps i).filterMap (Op.action l i) = schedule l i.query (reference i) := by
  rw [sel.plan]
  have tail : (knownOps i).filterMap (Op.action l i) =
      if (response i).extend.isSome then [] else [.close] := by
    unfold response receipt
    by_cases first : (chosen i).total = 0 <;>
      by_cases more : (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) <;>
      simp only [knownOps,setLimitOps,increaseOps,first,more,if_true,if_false] <;> rfl
  have rest : (prepareOps i).filterMap (Op.action l i) = schedule l i.query
      (some ⟨indexOf i,selected i,visits (start i.query) ((entries i.query).getD []),response i⟩) := by
    rw [prepareOps,List.filterMap_cons,List.filterMap_append,tail,walk,List.filterMap_append,walk_order]
    simp only [Op.action,List.filterMap_cons,List.filterMap_nil,List.append_nil]
    rfl
  unfold selectOps
  split <;> exact rest

theorem rejected_order (l : Layout) (bad : accept i = none) :
    schedule l i.query (reference i) = [] := by
  rw [reference,bad]
  rfl

theorem route_order (l : Layout) (i : Input) :
    (route i).filterMap (Op.action l i) = schedule l i.query (reference i) := by
  by_cases full : i.id.length = 8
  · by_cases size : number i.query 1 ≠ none
    · by_cases list : entries i.query ≠ none
      · have present : i.query.children[2]? ≠ none := by
          obtain ⟨xs,eq⟩ := Option.ne_none_iff_exists'.mp list
          rw [entries_iff.mp eq]
          exact nofun
        by_cases hit : matched i ≠ none
        · simp only [route,idSizeOps,totalFieldOps,totalItemOps,totalTestOps,saveCountOps,
            recordsFieldOps,presentOps,kindOps,saveRootOps,loadIdOps,identifyOps,matchTestOps,
            if_pos full,if_pos size,if_pos present,if_pos list,if_pos hit]
          exact accepted_order l (select_request full size list hit)
        · rw [rejected_order l (not_selected (.inr (.inr (.inr (not_not.mp hit)))))]
          simp only [route,idSizeOps,totalFieldOps,totalItemOps,totalTestOps,saveCountOps,
            recordsFieldOps,presentOps,kindOps,saveRootOps,loadIdOps,identifyOps,matchTestOps,
            if_pos full,if_pos size,if_pos present,if_pos list,if_neg hit]
          rfl
      · rw [rejected_order l (not_selected (.inr (.inr (.inl (not_not.mp list)))))]
        simp only [route,idSizeOps,totalFieldOps,totalItemOps,totalTestOps,saveCountOps,
          recordsFieldOps,presentOps,kindOps,if_pos full,if_pos size,if_neg list]
        split <;> rfl
    · rw [rejected_order l (not_selected (.inr (.inl (not_not.mp size))))]
      simp only [route,idSizeOps,totalFieldOps,totalItemOps,totalTestOps,if_pos full,if_neg size]
      rfl
  · rw [rejected_order l (not_selected (.inl full))]
    rw [route,idSizeOps,if_neg full]
    rfl

theorem Result.reject (out : Result l i d code m n) (bad : accept i = none) :
    LookupAdvance.Unchanged l m n := by
  cases out with
  | rejected _ keep => exact keep
  | extended data | ended data =>
    have sel := data.1.choose_spec.1.selected
    rw [sel] at bad
    contradiction

end Discv5.OnNodes
