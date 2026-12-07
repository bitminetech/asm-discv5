import Proofs.Discv5LocalRecordX86_64Unique

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 6500

theorem capacity_public {s u : Cpu} (pub : PublicEq s u) : capacityTrace s = capacityTrace u := by
  simp only [capacityTrace, headerTrace, compareTrace, prepareTrace, spillTrace, spillEvent, spillAddress,
    plain, readAccess, lengthField, pub.pc, pub.sp, pub.cache, pub.buffer, pub.capacity]

theorem return_public {s u : Cpu} (pub : PublicEq s u) : returnTrace s = returnTrace u := by
  simp only [returnTrace, popTrace, popEvent, spillAddress, plain, readAccess, pub.pc, pub.sp]

theorem expected_public {s u : Cpu} (pub : PublicEq s u) : expectedTrace s = expectedTrace u := by
  have head := capacity_public pub
  have tail := return_public pub
  have same : Fits s ↔ Fits u := by
    change headerSize + originSize s ≤ bufferSize s ↔ _
    rw [pub.length, pub.capacity]
  unfold expectedTrace
  by_cases hs : Fits s
  · rw [if_pos hs, if_pos (same.mp hs)]
    simp only [successTrace, beforeCopyTrace, afterCopyTrace, payloadTrace, copyTrace, copyPC, payload, origin,
      bytesField, plain, writeAccess, spillAddress, head, tail, pub.pc, pub.sp, pub.buffer, pub.length, pub.cache]
  · rw [if_neg hs, if_neg (fun h => hs (same.mpr h))]
    simp only [shortTrace, head, tail]

theorem same_public_trace (copy : CheckedCopy) : requirements.publicTrace := by
  intro ga gb s u t v trace other a b pub actual executed
  exact (trace_exact copy a actual).trans ((expected_public pub).trans (trace_exact copy b executed).symm)

end Discv5.LocalRecord.X86_64
