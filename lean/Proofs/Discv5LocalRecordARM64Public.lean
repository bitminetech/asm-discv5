import Proofs.Discv5LocalRecordARM64Unique

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

def expectedTrace (s : State) : Transcript :=
  if Fits s then successTrace s (copyTrace s) else shortTrace s

theorem run {s : State} (copy : CheckedCopy) (entry : Entry s) :
    ∃ t, Completed s t (expectedTrace s) ∧ (expectedTrace s).length ≤ 1535 ∧ Result s t ∧ Frame s t.mem ∧
      t.status = .Running ∧ t.pc = retPC s ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
        t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  unfold expectedTrace
  split
  · exact successful_run copy entry ‹Fits s›
  · exact unsuccessful_run entry ‹¬Fits s›

theorem trace_exact {s t : State} {trace : Transcript} (copy : CheckedCopy) (entry : Entry s)
    (actual : Completed s t trace) : trace = expectedTrace s := by
  obtain ⟨_, expected, _⟩ := run copy entry
  exact (complete_unique copy entry actual expected).2

theorem capacity_public {s u : State} (pub : PublicEq s u) : capacityTrace s = capacityTrace u := by
  simp only [capacityTrace, entryTrace, compareTrace, Discv5.Bucket.ARM64.setupTrace,
    Discv5.Bucket.ARM64.saveTrace, Discv5.Bucket.ARM64.stack, initialTrace, lengthField,
    pub.code, pub.sp, pub.cache, pub.buffer, pub.bound]

theorem finish_public {s u : State} (pub : PublicEq s u) : finishTrace s = finishTrace u := by
  simp only [finishTrace, restoreTrace, restoreEvent, stack, pub.code, pub.sp]

theorem public_trace_exact {s u : State} (pub : PublicEq s u) : expectedTrace s = expectedTrace u := by
  have cap := capacity_public pub
  have last := finish_public pub
  have fits : Fits s ↔ Fits u := by
    change headerSize + originSize s ≤ bufferSize s ↔ _
    rw [pub.length, pub.bound]
  unfold expectedTrace
  by_cases hs : Fits s
  · rw [if_pos hs, if_pos (fits.mp hs)]
    simp only [successTrace, beforeCopyTrace, afterCopyTrace, payloadTrace, copyTrace, copyPC, payload, origin,
      bytesField, cap, last, pub.code, pub.buffer, pub.length, pub.cache]
  · rw [if_neg hs, if_neg (fun h => hs (fits.mpr h))]
    simp only [shortTrace, cap, last]

theorem same_public_trace (copy : CheckedCopy) : requirements.publicTrace := by
  intro s u t v left right a b pub actual other
  exact (trace_exact copy a actual).trans ((public_trace_exact pub).trans (trace_exact copy b other).symm)

theorem checked_contract {s t : State} {trace : Transcript} (copy : CheckedCopy) (entry : Entry s)
    (actual : Completed s t trace) :
    Result s t ∧ Frame s t.mem ∧ t.status = .Running ∧ t.pc = retPC s ∧ t.sp = s.sp ∧
      Nonvolatile s t ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨u, expected, _, facts⟩ := run copy entry
  obtain ⟨rfl, _⟩ := complete_unique copy entry actual expected
  exact facts

end Discv5.LocalRecord.ARM64
