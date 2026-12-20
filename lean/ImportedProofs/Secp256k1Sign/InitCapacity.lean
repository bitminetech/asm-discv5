import ImportedProofs.Secp256k1Sign.InitEntries

namespace Discv5.Init

open EntrySet (Entry)
open RecordBuild (field fields payload)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

private theorem update_room (xs : List Entry) (e : Entry) (space : xs.length < EntrySet.capacity) :
    (EntrySet.update xs e).1 ≠ .full ∧ (EntrySet.update xs e).2.length ≤ xs.length + 1 := by
  unfold EntrySet.update EntrySet.decideUpdate
  dsimp only
  split
  · rename_i h
    simp only [if_pos space] at h
    split at h
    · split at h <;> cases h
    · cases h
  · simp
  · simp
    omega

private theorem stage (xs ws : List Entry) (space : xs.length + ws.length ≤ EntrySet.capacity)
    (prior : ∀ e ∈ xs, Small e) (new : ∀ e ∈ ws, Small e) :
    let y := SetEndpoint.update xs ws
    y.1 = false ∧ y.2.length ≤ xs.length + ws.length ∧ ∀ e ∈ y.2, Small e := by
  induction ws generalizing xs with
  | nil => exact ⟨rfl,le_rfl,prior⟩
  | cons e ws ih =>
    rw [List.length_cons] at space
    obtain ⟨ok,size⟩ := update_room xs e (by omega)
    have after : ∀ a ∈ (EntrySet.update xs e).2, Small a := by
      rw [SetEndpoint.update_entries_eq]
      intro a mem
      rcases SetEndpoint.upsert_members mem with rfl | old
      · exact new a (.head _)
      · exact prior a old
    have next := ih _ (by omega) after (fun a mem => new a (.tail _ mem))
    rw [SetEndpoint.update,List.foldl_cons]
    simp only [Bool.false_or,decide_eq_false ok,List.length_cons]
    exact ⟨next.1,le_trans next.2.1 (by omega),next.2.2⟩

private theorem fields_bound (xs : List Entry) (ok : ∀ e ∈ xs, Small e) :
    (fields xs).length ≤ 46 * xs.length := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    obtain ⟨_,key,value⟩ := ok x (.head _)
    have bound (bs : List UInt8) (h : bs.length ≤ 33) : (field bs).length ≤ 2 + bs.length := by
      unfold field
      simpa only [List.length_map] using RecordBuild.short_field (bs.map UInt8.toBitVec)
        (by rw [List.length_map]; omega)
    have tail := ih (fun e mem => ok e (.tail _ mem))
    have a := bound _ (show x.key.length ≤ 33 by omega)
    have b := bound _ value
    change (field x.key ++ field x.value ++ fields xs).length ≤ _
    rw [List.length_append,List.length_append,List.length_cons]
    omega

theorem room {c : Config} {d : Fn} (ok : c.scalar = some d) :
    (SetEndpoint.update (base c d).entries c.writes).1 = false ∧
    (c.record d).entries.length ≤ 4 ∧ (payload (c.record d)).length ≤ 193 := by
  have two : (base c d).entries.length = 2 := rfl
  obtain ⟨writes,items⟩ := writes_small c
  have space : (base c d).entries.length + c.writes.length ≤ EntrySet.capacity := by
    rw [two,EntrySet.capacity]
    omega
  obtain ⟨accepted,count,small⟩ := stage _ _ space (base_small ok) items
  have four : (c.record d).entries.length ≤ 4 := le_trans count (by omega)
  have enc := fields_bound (c.record d).entries small
  have seq := RLPUInt.reference_bound (c.record d).seq.toBitVec
  refine ⟨accepted,four,?_⟩
  rw [payload,List.length_append]
  omega

end Discv5.Init
