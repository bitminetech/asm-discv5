import Proofs.Discv5CandidateInsertRISCV64Closed
import Proofs.Discv5CandidateInsertRISCV64TraceData

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem checked_native_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ trace final, Replay base (link s) s trace final ∧ final.regs.get? .PC = some (link s) ∧
      trace.length ≤ 26000 ∧ Frame p s final ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s final = (result p s).2 ∧
      (∀ e ∈ trace, DataGranted p s e ∧
        ∀ g ∈ e.fetches, ∀ i < g.2,
          InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) ∧
          p.ordinary (p.physical (g.1 + BitVec.ofNat 64 i))) := by
  obtain ⟨trace, final, run, pc, bound, data⟩ := native_granted_witness entry checked_callees
  obtain ⟨frame, sp, saved, ret, active⟩ := native_reference_universal entry checked_callees run pc
  refine ⟨trace, final, run, pc, bound, frame, sp, saved, ret, active, ?_⟩
  intro e included
  refine ⟨data e included, ?_⟩
  intro g seen i fit
  obtain ⟨code, executable⟩ := replay_fetch_granted entry run e included g seen i fit
  exact ⟨code, executable, (entry.platform.execGrant _ code).2⟩

end Discv5.CandidateInsert.RISCV64
