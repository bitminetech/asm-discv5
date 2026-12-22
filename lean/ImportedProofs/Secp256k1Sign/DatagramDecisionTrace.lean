import ImportedProofs.Secp256k1Sign.DatagramDecision

namespace Discv5.OnDatagram

variable {i j : Input} {x y : Word}

theorem Public.success (h : Public i j) : status i = 0 ↔ status j = 0 := by
  have flag := h.flag
  unfold status
  cases a : reference i <;> cases b : reference j <;> simp [a,b] at flag ⊢

theorem Public.test (h : Public i j) (ok : status i = 0)
    (left : ∀ d, reference i = some d → fromFlag x = d.destination)
    (right : ∀ d, reference j = some d → fromFlag y = d.destination) :
    (x = 0 ↔ y = 0) ∧ (x = 1 ↔ y = 1) := by
  have eq : fromFlag x = fromFlag y := by
    have flag := h.flag
    cases a : reference i with
    | none => exact ((drop_status i).mpr a ok).elim
    | some d =>
      cases b : reference j with
      | none => exact ((drop_status j).mpr b (h.success.mp ok)).elim
      | some e =>
        rw [left d a,right e b]
        simpa only [a,b,Option.map_some,Option.some.injEq] using flag
  have zero (z : Word) : fromFlag z = .message ↔ z = 0 := by
    unfold fromFlag
    split <;> rename_i e
    · simp [e]
    · split <;> simp only [reduceCtorEq,false_iff] <;> exact e
  have one (z : Word) : fromFlag z = .whoareyou ↔ z = 1 := by
    unfold fromFlag
    split <;> rename_i e
    · simp [e]
    · split <;> rename_i f <;> simp only [reduceCtorEq,false_iff,true_iff] <;> exact f
  exact ⟨by rw [← zero,← zero y,eq],by rw [← one,← one y,eq]⟩

end Discv5.OnDatagram
