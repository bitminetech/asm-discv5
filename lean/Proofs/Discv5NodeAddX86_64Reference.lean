import Proofs.Discv5NodeAddX86_64ReferenceProgress
import Requirements.Discv5NodeAddX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000

private theorem active_reference_context {g : Grants} {s : Cpu}
    (entry : Entry g s enr)
    (active : reference (view s) (decodedRecord s enr) ≠ .omit) :
    (Discv5.ENREndpoint.reference (inputFields s)).1 ≠ 0#64 ∧
      Discv5.Reference.byteEqual
        (fun j => s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 j))
        (fun j => s.mem.read (enrBase s + BitVec.ofNat 64 j)) 32 = 0#64 := by
  refine ⟨fun zero => active (rejected_reference entry zero), ?_⟩
  exact Classical.not_not.mp (fun same => active (self_reference entry same))

private theorem select_free_endpoint {s : Cpu} {bucket : Val}
    {chosen endpoint : Discv5.ENREndpoint.Endpoint}
    {i : Nat} {kind bucketByte : BitVec 8}
    (decision : selectFree (view s) bucket endpoint = .install i kind bucketByte chosen) :
    chosen = endpoint := by
  change (if (countView s bucket 1).count < 16 then
      (match (countView s bucket 1).free with
        | none => Decision.omit | some j => Decision.install j 1 (bucket.truncate 8) endpoint)
    else (match (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
      else (countView s bucket 2).oldest) with
      | none => Decision.omit | some j => Decision.install j 2 (bucket.truncate 8) endpoint)) =
        Decision.install i kind bucketByte chosen at decision
  by_cases small : (countView s bucket 1).count < 16
  · simp only [small, if_pos] at decision
    cases h : (countView s bucket 1).free <;> simp only [h] at decision <;> cases decision
    rfl
  · simp only [small, if_false] at decision
    cases h : (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
      else (countView s bucket 2).oldest) <;> simp only [h] at decision <;> cases decision
    rfl

theorem completed_install_bytes {g : Grants} {s t : Cpu} {events : List Access}
    (entry : Entry g s enr) (complete : Completed s t events)
    {i : Nat} {kind bucketByte : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (installed : reference (view s) (decodedRecord s enr) = .install i kind bucketByte endpoint) :
    (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
      installedByte s enr (endpointByte endpoint) kind bucketByte j) ∧
    t.mem.readSize .q (stateBase s+168#64) = (if nextRefresh s = 0#64 then now s + 1000#64 else nextRefresh s) := by
  obtain ⟨accepted, different⟩ := active_reference_context entry (by rw [installed]; intro h; cases h)
  have absent : findIndex s enr = none := by
    cases selected : findIndex s enr with
    | none => rfl
    | some j =>
      have impossible := installed
      rw [reference_known entry accepted (different_of_equal_zero different) selected] at impossible
      split at impossible <;> cases impossible
  have ep : endpoint = (Discv5.ENREndpoint.reference (inputFields s)).2 := by
    have choice := installed
    rw [reference_absent entry accepted (different_of_equal_zero different) absent] at choice
    split at choice
    · exact select_free_endpoint choice
    · cases choice
  subst endpoint
  obtain ⟨timer, _, bytes⟩ := completed_install_payload entry complete.1 complete.2 accepted different absent installed
  exact ⟨bytes, timer⟩

theorem completed_refresh_bytes {g : Grants} {s t : Cpu} {events : List Access}
    (entry : Entry g s enr) (complete : Completed s t events)
    {i : Nat} {endpoint : Discv5.ENREndpoint.Endpoint}
    (updated : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
      refreshedByte s enr endpoint (slotAddress (view s) i) j) ∧
    t.mem.readSize .q (stateBase s+168#64) = nextRefresh s := by
  obtain ⟨accepted, different⟩ := active_reference_context entry (by rw [updated]; intro h; cases h)
  cases selected : findIndex s enr with
  | none =>
    rw [reference_absent entry accepted (different_of_equal_zero different) selected] at updated
    split at updated
    · let bucket := BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id)
      let ep := (Discv5.ENREndpoint.reference (inputFields s)).2
      change (if (countView s bucket 1).count < 16 then
        (match (countView s bucket 1).free with
          | none => Decision.omit | some k => Decision.install k 1 (bucket.truncate 8) ep)
        else (match (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
          else (countView s bucket 2).oldest) with
          | none => Decision.omit | some k => Decision.install k 2 (bucket.truncate 8) ep)) =
            Decision.refresh i endpoint at updated
      split at updated <;> split at updated <;> cases updated
    · cases updated
  | some j =>
    rw [reference_known entry accepted (different_of_equal_zero different) selected] at updated
    split at updated
    · rename_i admitted
      cases updated
      simp only [Bool.and_eq_true] at admitted
      exact ⟨(completed_refresh_payload entry complete.1 complete.2 accepted different selected
        (of_decide_eq_true admitted.1) admitted.2).2,
        completed_known_timer entry complete.1 complete.2 accepted different selected⟩
    · cases updated

theorem native_reference_equal : requirements.reference := by
  intro g s t enr events entry complete
  have result := completed_reference_pointer entry complete.1 complete.2
  refine ⟨result.1, ?_, ?_, completed_unchanged entry complete.1 complete.2, result.2.2.2.1⟩
  · intro i marker bucket ep installed
    refine ⟨?_, completed_install_bytes entry complete installed⟩
    rw [result.1, installed]
    rfl
  · intro i ep updated
    refine ⟨?_, completed_refresh_bytes entry complete updated⟩
    rw [result.1, updated]
    rfl

end Discv5.NodeAdd.X86_64
