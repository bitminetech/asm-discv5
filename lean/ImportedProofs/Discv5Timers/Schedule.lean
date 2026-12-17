import ImportedProofs.Discv5Timers.Route

namespace Discv5.Timers

theorem request_order (i : Input) (slots : List Nat) :
    (slots.flatMap (inspect i)).filterMap (Op.action i) = slots.filterMap (retirement i) := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih,List.filterMap_cons]
    by_cases due : (i.request j).expired i.now <;> simp [inspect,retirement,due,Op.action]

theorem scan_order (i : Input) (slots : List Nat) :
    (slots.map Op.scan).filterMap (Op.action i) = [] := by
  induction slots with
  | nil => rfl
  | cons j js ih => exact ih

theorem peer_order (i : Input) (a : Bool) :
    (peers i a).filterMap (Op.action i) = liveness i a := by
  unfold peers liveness
  split
  · rw [List.filterMap_append,List.filterMap_append,scan_order]
    unfold checkPeer
    cases oldest i NodeFind.slotCount <;> cases a <;> rfl
  · rfl

theorem refresh_order (i : Input) :
    (replenish i).filterMap (Op.action i) = refresh i := by
  unfold replenish refresh
  split <;> rfl

theorem advance_order (i : Input) (slots : List Nat) :
    (slots.flatMap progress).filterMap (Op.action i) = slots.map Action.advance := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih]
    rfl

theorem route_order (i : Input) (a : Bool) :
    (route i a).filterMap (Op.action i) = reference i a := by
  unfold route reference
  simp only [List.filterMap_append,request_order,peer_order,refresh_order,advance_order]
  change ((([] ++ _) ++ _) ++ _ ++ []) ++ _ ++ [] = _
  simp only [List.nil_append,List.append_nil]

theorem requests_size (i : Input) (slots : List Nat) :
    (slots.flatMap (inspect i)).length ≤ 3 * slots.length := by
  induction slots with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have h : (inspect i j).length ≤ 3 := by unfold inspect; split <;> simp
    omega

theorem peers_size (i : Input) (a : Bool) : (peers i a).length ≤ 448 := by
  have h : (checkPeer i a).length ≤ 4 := by
    unfold checkPeer
    cases oldest i NodeFind.slotCount <;> cases a <;> simp
  unfold peers
  split
  · rw [List.length_append,List.length_append,List.length_map,List.length_range]
    change 2 + 442 + _ ≤ _
    omega
  · decide

theorem route_size (i : Input) (a : Bool) : (route i a).length ≤ 558 := by
  have h := requests_size i (List.range 32)
  rw [List.length_range] at h
  have p := peers_size i a
  have r : (replenish i).length ≤ 3 := by unfold replenish; split <;> simp
  unfold route
  simp only [List.length_append]
  change 1 + _ + _ + _ + 1 + 8 + 1 ≤ _
  omega

theorem counter_eq {n k : Nat} (h : n < 2^64) (hk : k < 2^64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
  constructor
  · intro e
    have eq := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hk] at eq
  · exact congrArg _

end Discv5.Timers
