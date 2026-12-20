import ImportedProofs.Secp256k1Sign.RecordState

namespace Discv5.RecordBuild
open EntrySet (Entry entriesOffset slotSize keyOffset valueOffset)
open Discv5.Imported.Secp256k1Sign.Supplier
open Crypto.Secp256k1.Sign (Result)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def slot (i : Nat) := entriesOffset + slotSize * i
def prefixBytes (x : Input) (i : Nat) : Bytes :=
  RLPUInt.reference x.seq.toBitVec ++ fields (x.entries.take i)

theorem prefix_zero (x : Input) : prefixBytes x 0 = RLPUInt.reference x.seq.toBitVec := by
  simp [prefixBytes,fields]

theorem prefix_end (x : Input) : prefixBytes x x.entries.length = payload x := by
  simp [prefixBytes,payload]

theorem prefix_rest (x : Input) (i : Nat) :
    prefixBytes x i ++ fields (x.entries.drop i) = payload x := by
  simp only [prefixBytes,payload,List.append_assoc,fields,← List.flatMap_append,List.take_append_drop]

theorem prefix_bound (x : Input) (ok : x.Valid) (i : Nat) :
    (prefixBytes x i).length ≤ 1353 := by
  have room := payload_space x ok
  rw [← prefix_rest x i,List.length_append] at room
  omega

theorem prefix_next (x : Input) (i : Nat) (within : i < x.entries.length) :
    prefixBytes x (i + 1) = prefixBytes x i ++ field x.entries[i].key ++ field x.entries[i].value := by
  rw [prefixBytes,List.take_succ_eq_append_getElem within,prefixBytes]
  simp only [fields,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

/-- Conditions for both byte-string calls in an iteration. The input extent
    follows from the 96-byte slot and the independently supplied table size. -/
structure Iteration (x : Input) (i : Nat) (e : Entry) : Prop where
  present : x.entries[i]? = some e
  keyLength : 0 < e.key.length ∧ e.key.length ≤ 16
  valueLength : e.value.length ≤ 64
  metadata : 504 ≤ slot i ∧ slot i + 2 ≤ slot i + keyOffset
  key : slot i + keyOffset + e.key.length ≤ slot i + valueOffset
  value : slot i + valueOffset + e.value.length ≤ slot (i + 1)
  next : slot (i + 1) = slot i + 96 ∧ slot (i + 1) ≤ 2040
  remaining : x.entries.length - i = x.entries.length - (i + 1) + 1
  cursor : prefixBytes x (i + 1) = prefixBytes x i ++ field e.key ++ field e.value
  afterKey : (prefixBytes x i).length + (field e.key).length ≤ 1353
  afterValue : (prefixBytes x i).length + (field e.key).length + (field e.value).length ≤ 1353

theorem iteration (x : Input) (ok : x.Valid) (i : Nat) (within : i < x.entries.length) :
    Iteration x i x.entries[i] := by
  have count : x.entries.length ≤ 16 := ok.1
  obtain ⟨positive,key,value⟩ := ok.2 _ (List.getElem_mem within)
  change x.entries[i].key.length ≤ 16 at key
  change x.entries[i].value.length ≤ 64 at value
  have cursor := prefix_next x i within
  have bound := prefix_bound x ok (i+1)
  rw [cursor,List.length_append,List.length_append] at bound
  refine ⟨List.getElem?_eq_getElem within,⟨positive,key⟩,value,?_,?_,?_,?_,by omega,cursor,by omega,bound⟩
  all_goals
    simp only [slot,entriesOffset,slotSize,keyOffset,valueOffset]
    omega

/-- Loop induction for a machine state carrying an index, or an equivalent
    remaining count, together with the exact output cursor. -/
theorem encode_loop {x : Input} (ok : x.Valid) (Inv : Nat → Bytes → Prop)
    (start : Inv 0 (RLPUInt.reference x.seq.toBitVec))
    (step : ∀ i e, Iteration x i e → Inv i (prefixBytes x i) →
      Inv (i+1) (prefixBytes x i ++ field e.key ++ field e.value)) :
    Inv x.entries.length (payload x) := by
  have all : ∀ i ≤ x.entries.length, Inv i (prefixBytes x i) := by
    intro i bound
    induction i with
    | zero => rw [prefix_zero]; exact start
    | succ i ih =>
      have it := iteration x ok i bound
      rw [it.cursor]
      exact step _ _ it (ih (by omega))
  rw [← prefix_end]
  exact all _ (Nat.le_refl _)

def plan (x : Input) (r : Result) : List Edge :=
  [.sequence] ++ x.entries.flatMap (fun _ => [.key,.value]) ++
  if (payload x).length > 233 then [] else
    [.contentHeader,.contentCopy,.digest,.sign] ++
    if r.status ≠ 0 then [] else
      [.recordHeader,.signature,.payload] ++
      if (publish x r).1 = 0 then [.publish] else []

theorem plan_public (x : Input) (a b : Result)
    (released : (publish x a).1 = (publish x b).1) : plan x a = plan x b := by
  unfold plan
  by_cases large : (payload x).length > 233
  · rw [if_pos large,if_pos large]
  · have fits := Nat.le_of_not_gt large
    have same := record_status fits fits released
    rw [same,released]

theorem plan_bound (x : Input) (ok : x.Valid) (r : Result) : (plan x r).length ≤ 41 := by
  have count : x.entries.length ≤ 16 := ok.1
  have two (xs : List Entry) :
      (xs.flatMap (fun _ => [Edge.key,Edge.value])).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [List.length_cons,List.length_nil]
      omega
  simp only [plan,List.length_append,two,List.length_cons,List.length_nil]
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

end Discv5.RecordBuild
