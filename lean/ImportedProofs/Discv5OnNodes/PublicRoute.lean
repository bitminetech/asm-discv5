import ImportedProofs.Discv5LookupAdvance.Plan

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

/-- Public control data for the candidate scan. In particular, the key,
    endpoint, seven padding bytes and discovery counter are absent. -/
def scanKey (c : Candidate) := (c.peer.id,c.state)

structure ScanAgreement (i r : Input) : Prop where
  slot : i.lookup = r.lookup
  active : i.active = r.active
  target : i.target = r.target
  keys : i.candidates.map scanKey = r.candidates.map scanKey
  free : i.free = r.free

inductive Choice where
  | body (part : Local)
  | distances (pos : Nat)
  | request (pos : Nat) (kind count distances : Word) (allocated : Option (Fin 32))
  | done

def Op.choice : Op → Choice
  | .body part => .body part
  | .distances n => .distances n
  | .request n t _ => .request n t.kind t.count t.distances t.allocated
  | .done => .done

variable {i r : Input} {xs ys : List Candidate}

theorem scan_count (keys : xs.map scanKey = ys.map scanKey) (pos : Nat) :
    countOps pos xs = countOps pos ys := by
  induction xs generalizing ys pos with
  | nil => cases ys <;> simp_all [countOps]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,scanKey,Prod.mk.injEq] at keys
      rw [countOps,countOps,ih keys.2,asked,asked,keys.1.2]

theorem filter_count (keys : xs.map scanKey = ys.map scanKey) (k : Word) :
    (xs.filter (fun a => a.state == k)).length =
      (ys.filter (fun a => a.state == k)).length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,scanKey,Prod.mk.injEq] at keys
      rw [List.filter_cons,List.filter_cons,keys.1.2]
      split <;> simp only [List.length_cons,ih keys.2]

theorem ScanAgreement.queries (h : ScanAgreement i r)
    (keys : xs.map scanKey = ys.map scanKey) (pos pending : Nat)
    (free : List (Fin 32)) (left right : List (Nat × Attempt)) :
    (queryOps i pos pending free left xs).map Op.choice =
      (queryOps r pos pending free right ys).map Op.choice := by
  induction xs generalizing ys pos pending free left right with
  | nil => cases ys <;> simp_all [queryOps]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,scanKey,Prod.mk.injEq] at keys
      have fresh : eligible x = eligible y := by rw [eligible,eligible,keys.1.2]
      have step := ih keys.2
      rw [queryOps,queryOps,fresh]
      split
      · split
        · simp only [List.map_cons,Op.choice,attempt,h.slot,h.target,keys.1.1]
          repeat' first | apply congrArg (List.cons _)
          exact step _ _ _ _ _
        · simp only [List.map_cons]
          rw [step _ _ _ left right]
      · simp only [List.map_cons]
        rw [step _ _ _ left right]

theorem ScanAgreement.order (h : ScanAgreement i r) :
    (route i).map Op.choice = (route r).map Op.choice := by
  have pending : i.pending = r.pending := filter_count h.keys 1
  have fresh : i.fresh = [] ↔ r.fresh = [] := by
    have len : i.fresh.length = r.fresh.length := filter_count h.keys 0
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]
  rw [route,route,h.active]
  split
  · rfl
  · rw [scan_count h.keys,pending,h.free]
    simp only [List.map_append,fresh,h.queries h.keys 0 r.pending r.free [] []]

theorem ScanAgreement.at_index (h : ScanAgreement i r) {pos : Nat} {a b : Candidate}
    (left : i.candidates[pos]? = some a) (right : r.candidates[pos]? = some b) :
    a.peer.id = b.peer.id ∧ a.state = b.state := by
  have eq := congrArg (fun xs => xs[pos]?) h.keys
  simpa only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq,
    scanKey,Prod.mk.injEq] using eq

end Discv5.LookupAdvance
