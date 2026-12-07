import Proofs.Discv5BucketARM64Safety

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

private theorem saves_public {s t : State} (pc : s.pc = t.pc) (sp : (stack s).base = (stack t).base)
    (n : Nat) : saveTrace s n = saveTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [saveTrace, ih, pc, sp]

private theorem head_public {s t : State} (shared : SamePublic s t) : headTrace s = headTrace t := by
  rcases shared with ⟨pc, sp, _⟩
  simp only [headTrace, setupTrace, pc, sp, saves_public pc sp]

private theorem tail_public {s t : State} (shared : SamePublic s t) : tailTrace s = tailTrace t := by
  rcases shared with ⟨pc, sp, _⟩
  simp only [tailTrace, restorationTrace, restorationEvent, returnTrace, pc, sp]

private theorem log_public {s t : State} (left : Entry s) (right : Entry t) (shared : SamePublic s t) :
    Discv5.LogDistance.ARM64.SamePublic (entered s) (entered t) := by
  obtain ⟨pc, sp, _, a, b, words⟩ := shared
  refine ⟨congrArg target pc, a, b, sp, congrArg resume pc, ?_⟩
  intro i hi
  obtain ⟨localWord, remoteWord⟩ := words i hi
  change (Discv5.LogDistance.ARM64.idWord (entered s).mem (localId s).base i =
    Discv5.LogDistance.ARM64.idWord (entered t).mem (localId t).base i) ∧
    (Discv5.LogDistance.ARM64.idWord (entered s).mem (candidateId s).base i =
    Discv5.LogDistance.ARM64.idWord (entered t).mem (candidateId t).base i)
  rw [idWord_spill left (.inl rfl) i hi, idWord_spill right (.inl rfl) i hi,
    idWord_spill left (.inr rfl) i hi, idWord_spill right (.inr rfl) i hi]
  exact ⟨localWord, remoteWord⟩

theorem public_trace (proof : Discv5.LogDistance.ARM64.EqualStatement)
    {s t u v : State} {a b : List Access} (e1 : Entry s) (e2 : Entry t) (shared : SamePublic s t)
    (left : Completed s u a) (right : Completed t v b) : a = b := by
  obtain ⟨c, p, ranS, _, completeS⟩ := completed_witness proof e1
  obtain ⟨d, q, ranT, _, completeT⟩ := completed_witness proof e2
  have sameCall := proof.publicTrace _ _ _ _ _ _ (log_entry e1) (log_entry e2) (log_public e1 e2 shared) ranS ranT
  have f1 := (left.1.unique completeS.1 left.2 completeS.2).2
  have f2 := (right.1.unique completeT.1 right.2 completeT.2).2
  rw [f1, f2, callTrace, callTrace, head_public shared, tail_public shared, sameCall]

theorem public_ids {s t : State} (shared : SamePublic s t) :
    recordedLocalId s = recordedLocalId t ∧ recordedCandidateId s = recordedCandidateId t := by
  obtain ⟨_, _, _, _, _, words⟩ := shared
  constructor <;> simp only [recordedLocalId, recordedCandidateId, Discv5.LogDistance.ARM64.readNodeId]
  · rw [(words 0 (by decide)).1, (words 1 (by decide)).1, (words 2 (by decide)).1, (words 3 (by decide)).1]
  · rw [(words 0 (by decide)).2, (words 1 (by decide)).2, (words 2 (by decide)).2, (words 3 (by decide)).2]

theorem peer_public {s : State} {other : Memory} (entry : Entry s)
    (stable : StableLoan s other) : SamePublic s {s with mem := other} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  have unchanged (r : Region)
      (valid : r.Valid) (size : r.size = 32) (owns : ∀ addr, r.Contains addr → Protected s addr) :
      Discv5.LogDistance.ARM64.idWord s.mem r.base i =
        Discv5.LogDistance.ARM64.idWord other r.base i := by
    unfold Discv5.LogDistance.ARM64.idWord
    apply congrArg rev64
    apply read64_same
    intro j hj
    apply (stable _ ?_).symm
    apply owns
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid (by rw [size]; omega)
  exact ⟨unchanged _ entry.localIdValid rfl (fun _ h => .inr (.inr (.inl h))),
    unchanged _ entry.candidateIdValid rfl (fun _ h => .inr (.inr (.inr (.inl h))))⟩

end Discv5.Bucket.ARM64
