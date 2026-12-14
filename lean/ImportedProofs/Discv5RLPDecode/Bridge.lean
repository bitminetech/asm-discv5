import ImportedProofs.Discv5RLPDecode.Expected

namespace Discv5.RLPDecode

open Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem Invocation.result_of_supplier {i : Invocation} {mem : Memory} {status : Nat}
    (result : i.call.resultAt mem status) :
    i.resultAt mem status := by
  unfold Invocation.resultAt
  cases decoded : reference i.site i.bytes with
  | error failure =>
    have supplierDecoded : rlp_decode i.bytes i.items.bytes = .error failure := by
      rw [i.capacity]
      exact decoded
    simp only [Invocation.call, Call.resultAt, supplierDecoded] at result
    refine ⟨result, ?_, ?_⟩
    · rw [result]
      cases failure
      case ok => exact False.elim (ne_ok_status _ _ decoded)
      all_goals decide
    · intro value accepted
      obtain ⟨rows, parsed⟩ := (accepts_ethlib i.admitted).mpr ⟨value, accepted⟩
      rw [decoded] at parsed
      cases parsed
  | ok records =>
    have supplierDecoded : rlp_decode i.bytes i.items.bytes = .ok records := by
      rw [i.capacity]
      exact decoded
    simp only [Invocation.call, Call.resultAt, supplierDecoded] at result
    exact ⟨result.1, result.2, canonical_table decoded⟩

private theorem Invocation.public_of_consumer {i j : Invocation} (same : i.samePublic j) :
    i.call.samePublic j.call :=
  ⟨same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2⟩

theorem of_supplier {S : Type} {target : Target S}
    (supplier : Rlp.Baseline.Equal target .decode) : Equal target := by
  constructor
  · intro i p a initial peer entry keep
    obtain ⟨final, events, run, returned, result, steps, safe, effects, timing, disclosures, input, code⟩ :=
      supplier.execution _ _ _ _ _ entry keep
    exact ⟨final, events, run, returned, Invocation.result_of_supplier result, steps, safe,
      effects, timing, disclosures, input i.encoded (by simp [Invocation.call, Call.inputs]), code⟩
  · intro i p a initial final events entry run addr outsideStack outsideItems
    apply supplier.frame _ _ _ _ entry final events run addr outsideStack
    intro w member
    have same : w = i.items := by simpa [Invocation.call, Call.mutableRegions] using member
    simpa [same] using outsideItems
  · intro i j p a initial other peer peerOther final otherFinal events otherEvents left right samePublic
      keep keepOther run runOther
    exact supplier.publicTrace _ _ _ _ _ _ _ _ left right (Invocation.public_of_consumer samePublic)
      keep keepOther _ _ _ _ run runOther
  · intro i j p a initial other peer peerOther final otherFinal events otherEvents left right samePublic
      keep keepOther run runOther addr inside before
    exact supplier.publicOutput _ _ _ _ _ _ _ _ left right (Invocation.public_of_consumer samePublic)
      keep keepOther _ _ _ _ run runOther i.items (by simp [Invocation.call, Call.mutableRegions])
      addr inside (by simp [Invocation.call, Call.permitsSecretOutput]) before

end Discv5.RLPDecode
