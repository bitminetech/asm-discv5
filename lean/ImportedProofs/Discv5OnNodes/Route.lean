import ImportedProofs.Discv5OnNodes.Flow

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def consume (v : Visit) : List Op :=
  [.body .inspect,.body (.advance v.index),.visit v.index v.item,.body .again]

def walk (i : Input) :=
  (visits (start i.query) ((entries i.query).getD [])).flatMap consume ++ [.body .inspect]

theorem walk_size (i : Input) :
    (walk i).length = 4*((entries i.query).getD []).length + 1 := by
  have each (vs : List Visit) : (vs.flatMap consume).length = 4*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4 + 4*vs.length = _
      omega
  rw [walk,List.length_append,each,visit_count]
  rfl

theorem walk_path (i : Input) :
    Path (Edge i) (.inspect (start i.query)) (walk i) .known := by
  have traverse (left right : List Item) (all : entries i.query = some (left ++ right)) :
      let j := start i.query + childrenRecords left
      Path (Edge i) (.inspect j) ((visits j right).flatMap consume ++ [.body .inspect]) .known := by
    induction right generalizing left with
    | nil =>
      rw [List.append_nil] at all
      dsimp only
      rw [← stop_eq all]
      exact .single .finished
    | cons x xs ih =>
      dsimp only
      let j := start i.query + childrenRecords left
      have hit : Child i.query j x := ⟨left,xs,all,rfl⟩
      have tail := ih (left ++ [x]) (by simpa using all)
      have pos : start i.query + childrenRecords (left ++ [x]) = j + subtreeRecords x := by
        simp [j,children_sum,Nat.add_assoc]
      dsimp only at tail
      rw [pos] at tail
      exact .cons (.inspect j x hit) (.cons (.advance j x hit)
        (.cons (.visit j x hit) (.cons (.again _) tail)))
  cases e : entries i.query with
  | none =>
    have empty : stop i.query = start i.query := by simp [stop,e,childrenRecords]
    have last : Path (Edge i) (.inspect (stop i.query)) [.body .inspect] .known :=
      .single .finished
    rw [empty] at last
    rw [walk,e]
    exact last
  | some xs =>
    have all := traverse [] xs e
    rw [walk,e]
    exact all

variable (i : Input)

def leaveOps (_i : Input) : List Op :=
  (.body .leave) :: []

theorem leave_path : Path (Edge i) .leave (leaveOps i) .returned :=
  .cons .leave (.nil _)

theorem leave_bound : (leaveOps i).length ≤ 1 := by
  rw [leaveOps,List.length_cons]
  decide

def extendOps (i : Input) : List Op :=
  (.body .extend) :: (leaveOps i)

theorem extend_path : Path (Edge i) .extend (extendOps i) .returned :=
  .cons .extend (leave_path i)

theorem extend_bound : (extendOps i).length ≤ 2 := by
  rw [extendOps,List.length_cons]
  have := leave_bound i
  omega

def afterEndOps (i : Input) : List Op :=
  (.body .afterEnd) :: (leaveOps i)

theorem afterEnd_path : Path (Edge i) .afterEnd (afterEndOps i) .returned :=
  .cons .afterEnd (leave_path i)

theorem afterEnd_bound : (afterEndOps i).length ≤ 2 := by
  rw [afterEndOps,List.length_cons]
  have := leave_bound i
  omega

def retireOps (i : Input) : List Op :=
  .retire :: (afterEndOps i)

theorem retire_path : Path (Edge i) .retire (retireOps i) .returned :=
  .cons .retire (afterEnd_path i)

theorem retire_bound : (retireOps i).length ≤ 3 := by
  rw [retireOps,List.length_cons]
  have := afterEnd_bound i
  omega

def increaseOps (i : Input) : List Op :=
  (.body .increase) :: (if (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) then (extendOps i) else (retireOps i))

theorem increase_path : Path (Edge i) .increase (increaseOps i) .returned := by
  unfold increaseOps
  split
  · exact .cons (.increase (by assumption)) (extend_path i)
  · exact .cons (.complete (by assumption)) (retire_path i)

theorem increase_bound : (increaseOps i).length ≤ 4 := by
  rw [increaseOps,List.length_cons]
  split
  · have := extend_bound i; omega
  · have := retire_bound i; omega

def setLimitOps (i : Input) : List Op :=
  (.body .setLimit) :: (increaseOps i)

theorem setLimit_path : Path (Edge i) .setLimit (setLimitOps i) .returned :=
  .cons .setLimit (increase_path i)

theorem setLimit_bound : (setLimitOps i).length ≤ 5 := by
  rw [setLimitOps,List.length_cons]
  have := increase_bound i
  omega

def knownOps (i : Input) : List Op :=
  (.body .known) :: (if (chosen i).total = 0 then (setLimitOps i) else (increaseOps i))

theorem known_path : Path (Edge i) .known (knownOps i) .returned := by
  unfold knownOps
  split
  · exact .cons (.known (by assumption)) (setLimit_path i)
  · exact .cons (.hasTotal (by assumption)) (increase_path i)

theorem known_bound : (knownOps i).length ≤ 6 := by
  rw [knownOps,List.length_cons]
  split
  · have := setLimit_bound i; omega
  · have := increase_bound i; omega

def prepareOps (i : Input) : List Op :=
  (.body .prepare) :: (walk i ++ (knownOps i))

theorem prepare_path : Path (Edge i) .prepare (prepareOps i) .returned :=
  .cons .prepare ((walk_path i).append (known_path i))

theorem prepare_bound : (prepareOps i).length ≤ 4*((entries i.query).getD []).length + 8 := by
  rw [prepareOps,List.length_cons,List.length_append,walk_size]
  have := known_bound i
  omega

def activateOps (i : Input) : List Op :=
  (.body .activate) :: (prepareOps i)

theorem activate_path : Path (Edge i) .activate (activateOps i) .returned :=
  .cons .activate (prepare_path i)

theorem activate_bound : (activateOps i).length ≤ 4*((entries i.query).getD []).length + 9 := by
  rw [activateOps,List.length_cons]
  have := prepare_bound i
  omega

def selectOps (i : Input) : List Op :=
  (.body .select) :: (if (chosen i).purpose = 1 then (activateOps i) else (prepareOps i))

theorem select_path : Path (Edge i) .select (selectOps i) .returned := by
  unfold selectOps
  split
  · exact .cons (.select (by assumption)) (activate_path i)
  · exact .cons (.notLookup (by assumption)) (prepare_path i)

theorem select_bound : (selectOps i).length ≤ 4*((entries i.query).getD []).length + 10 := by
  rw [selectOps,List.length_cons]
  split
  · have := activate_bound i; omega
  · have := prepare_bound i; omega

def matchTestOps (i : Input) : List Op :=
  (.body .matchTest) :: (if matched i ≠ none then (selectOps i) else (leaveOps i))

theorem matchTest_path : Path (Edge i) .matchTest (matchTestOps i) .returned := by
  unfold matchTestOps
  split
  · exact .cons (.matchTest (by assumption)) (select_path i)
  · exact .cons (.noRequest (by assumption)) (leave_path i)

theorem matchTest_bound : (matchTestOps i).length ≤ 4*((entries i.query).getD []).length + 11 := by
  rw [matchTestOps,List.length_cons]
  split
  · have := select_bound i; omega
  · have := leave_bound i; omega

def identifyOps (i : Input) : List Op :=
  .identify :: (matchTestOps i)

theorem identify_path : Path (Edge i) .identify (identifyOps i) .returned :=
  .cons .identify (matchTest_path i)

theorem identify_bound : (identifyOps i).length ≤ 4*((entries i.query).getD []).length + 12 := by
  rw [identifyOps,List.length_cons]
  have := matchTest_bound i
  omega

def loadIdOps (i : Input) : List Op :=
  .loadId :: (identifyOps i)

theorem loadId_path : Path (Edge i) .loadId (loadIdOps i) .returned :=
  .cons .loadId (identify_path i)

theorem loadId_bound : (loadIdOps i).length ≤ 4*((entries i.query).getD []).length + 13 := by
  rw [loadIdOps,List.length_cons]
  have := identify_bound i
  omega

def saveRootOps (i : Input) : List Op :=
  (.body .saveRoot) :: (loadIdOps i)

theorem saveRoot_path : Path (Edge i) .saveRoot (saveRootOps i) .returned :=
  .cons .saveRoot (loadId_path i)

theorem saveRoot_bound : (saveRootOps i).length ≤ 4*((entries i.query).getD []).length + 14 := by
  rw [saveRootOps,List.length_cons]
  have := loadId_bound i
  omega

def kindOps (i : Input) : List Op :=
  (.body .kind) :: (if entries i.query ≠ none then (saveRootOps i) else (leaveOps i))

theorem kind_path : Path (Edge i) .kind (kindOps i) .returned := by
  unfold kindOps
  split
  · exact .cons (.kind (by assumption)) (saveRoot_path i)
  · exact .cons (.notList (by assumption)) (leave_path i)

theorem kind_bound : (kindOps i).length ≤ 4*((entries i.query).getD []).length + 15 := by
  rw [kindOps,List.length_cons]
  split
  · have := saveRoot_bound i; omega
  · have := leave_bound i; omega

def presentOps (i : Input) : List Op :=
  (.body .present) :: (if i.query.children[2]? ≠ none then (kindOps i) else (leaveOps i))

theorem present_path : Path (Edge i) .present (presentOps i) .returned := by
  unfold presentOps
  split
  · exact .cons (.present (by assumption)) (kind_path i)
  · exact .cons (.missing (by assumption)) (leave_path i)

theorem present_bound : (presentOps i).length ≤ 4*((entries i.query).getD []).length + 16 := by
  rw [presentOps,List.length_cons]
  split
  · have := kind_bound i; omega
  · have := leave_bound i; omega

def recordsFieldOps (i : Input) : List Op :=
  .recordsField :: (presentOps i)

theorem recordsField_path : Path (Edge i) .recordsField (recordsFieldOps i) .returned :=
  .cons .recordsField (present_path i)

theorem recordsField_bound : (recordsFieldOps i).length ≤ 4*((entries i.query).getD []).length + 17 := by
  rw [recordsFieldOps,List.length_cons]
  have := present_bound i
  omega

def saveCountOps (i : Input) : List Op :=
  (.body .saveCount) :: (recordsFieldOps i)

theorem saveCount_path : Path (Edge i) .saveCount (saveCountOps i) .returned :=
  .cons .saveCount (recordsField_path i)

theorem saveCount_bound : (saveCountOps i).length ≤ 4*((entries i.query).getD []).length + 18 := by
  rw [saveCountOps,List.length_cons]
  have := recordsField_bound i
  omega

def totalTestOps (i : Input) : List Op :=
  (.body .totalTest) :: (if number i.query 1 ≠ none then (saveCountOps i) else (leaveOps i))

theorem totalTest_path : Path (Edge i) .totalTest (totalTestOps i) .returned := by
  unfold totalTestOps
  split
  · exact .cons (.totalTest (by assumption)) (saveCount_path i)
  · exact .cons (.invalidTotal (by assumption)) (leave_path i)

theorem totalTest_bound : (totalTestOps i).length ≤ 4*((entries i.query).getD []).length + 19 := by
  rw [totalTestOps,List.length_cons]
  split
  · have := saveCount_bound i; omega
  · have := leave_bound i; omega

def totalItemOps (i : Input) : List Op :=
  .totalItem :: (totalTestOps i)

theorem totalItem_path : Path (Edge i) .totalItem (totalItemOps i) .returned :=
  .cons .totalItem (totalTest_path i)

theorem totalItem_bound : (totalItemOps i).length ≤ 4*((entries i.query).getD []).length + 20 := by
  rw [totalItemOps,List.length_cons]
  have := totalTest_bound i
  omega

def totalFieldOps (i : Input) : List Op :=
  .totalField :: (totalItemOps i)

theorem totalField_path : Path (Edge i) .totalField (totalFieldOps i) .returned :=
  .cons .totalField (totalItem_path i)

theorem totalField_bound : (totalFieldOps i).length ≤ 4*((entries i.query).getD []).length + 21 := by
  rw [totalFieldOps,List.length_cons]
  have := totalItem_bound i
  omega

def idSizeOps (i : Input) : List Op :=
  (.body .idSize) :: (if i.id.length = 8 then (totalFieldOps i) else (leaveOps i))

theorem idSize_path : Path (Edge i) .idSize (idSizeOps i) .returned := by
  unfold idSizeOps
  split
  · exact .cons (.idSize (by assumption)) (totalField_path i)
  · exact .cons (.badId (by assumption)) (leave_path i)

theorem idSize_bound : (idSizeOps i).length ≤ 4*((entries i.query).getD []).length + 22 := by
  rw [idSizeOps,List.length_cons]
  split
  · have := totalField_bound i; omega
  · have := leave_bound i; omega

def route (i : Input) : List Op :=
  (.body .enter) :: (idSizeOps i)

theorem program_path : Path (Edge i) .entry (route i) .returned :=
  .cons .enter (idSize_path i)

theorem route_bound : (route i).length ≤ 4*((entries i.query).getD []).length + 23 := by
  rw [route,List.length_cons]
  have := idSize_bound i
  omega

theorem route_limit (valid : (shape i.query).Valid) : (route i).length ≤ 5143 := by
  have cost := route_bound i
  cases e : entries i.query with
  | none => simp [e] at cost; omega
  | some xs =>
    have size := visit_bound e valid
    rw [visit_count] at size
    rw [e,Option.getD_some] at cost
    omega

end Discv5.OnNodes
