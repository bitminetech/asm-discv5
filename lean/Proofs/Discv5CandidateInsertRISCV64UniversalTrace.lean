import Proofs.Discv5CandidateInsertRISCV64ClosedTrace
import Proofs.Discv5CandidateInsertRISCV64ClosedSafety
import Proofs.Discv5CandidateInsertRISCV64TraceDeterministic

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Every completed fetched execution has bounded, granted observations. -/
theorem checked_universal_trace_granted {p : Placement} {s final : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (run : Replay base (link s) s trace final)
    (returned : final.regs.get? .PC = some (link s)) :
    trace.length ≤ 26000 ∧ Frame p s final ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s final = (result p s).2 ∧
      (∀ e ∈ trace, DataGranted p s e ∧
        ∀ g ∈ e.fetches, ∀ i < g.2,
          InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) ∧
          p.ordinary (p.physical (g.1 + BitVec.ofNat 64 i))) := by
  obtain ⟨witness, resultState, witnessRun, witnessReturn, bound, frame, sp, saved, ret, active, grants⟩ :=
    checked_native_granted entry
  obtain ⟨sameTrace, sameState⟩ := replay_trace_unique entry run returned witnessRun witnessReturn
  cases sameTrace
  cases sameState
  exact ⟨bound, frame, sp, saved, ret, active, grants⟩


/-- Even an unfinished caller replay has a granted trace and extends to return. -/
theorem checked_prefix_trace_granted {p : Placement} {s current : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (run : Replay base (link s) s trace current) :
    ∃ suffix final, Replay base (link s) current suffix final ∧
      final.regs.get? .PC = some (link s) ∧ (trace ++ suffix).length ≤ 26000 ∧
      ∀ e ∈ trace, DataGranted p s e ∧
        ∀ g ∈ e.fetches, ∀ i < g.2,
          InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) ∧
          p.ordinary (p.physical (g.1 + BitVec.ofNat 64 i)) := by
  obtain ⟨whole, final, complete, returned, bound, _, _, _, _, _, grants⟩ := checked_native_granted entry
  obtain ⟨suffix, eq, extension⟩ := replay_trace_prefix entry complete returned run
  refine ⟨suffix, final, extension, returned, ?_, ?_⟩
  · simpa [← eq] using bound
  · intro e seen
    apply grants e
    rw [eq]
    exact List.mem_append_left suffix seen


/-- A byte touched by an instruction fetch, load, or store in the trace. -/
def TraceFootprint (trace : List Access) (a : Address) : Prop :=
  ∃ e ∈ trace,
    (∃ g ∈ e.fetches, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.read = some (addr, n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.write = some (addr, n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i)

theorem checked_trace_footprint {p : Placement} {s final : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (run : Replay base (link s) s trace final)
    (returned : final.regs.get? .PC = some (link s)) :
    ∀ a, TraceFootprint trace a → InputCode base a ∨ Readable p s a ∨ Writable s a := by
  obtain ⟨_, _, _, _, _, _, grants⟩ := checked_universal_trace_granted entry run returned
  rintro a ⟨e, member, fetch | read | write⟩
  · obtain ⟨g, inFetch, i, fits, rfl⟩ := fetch
    exact Or.inl ((grants e member).2 g inFetch i fits).1
  · obtain ⟨addr, n, hit, i, fits, rfl⟩ := read
    exact Or.inr (Or.inl (((grants e member).1).1 addr n hit i fits).1)
  · obtain ⟨addr, n, hit, i, fits, rfl⟩ := write
    exact Or.inr (Or.inr (((grants e member).1).2 addr n hit i fits).1)


/-- Completion leaves external machine effects and immutable inputs unchanged. -/
theorem checked_completion_effects {p : Placement} {s final : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (run : Replay base (link s) s trace final)
    (returned : final.regs.get? .PC = some (link s)) :
    Kept s final ∧ RAMFrame p.ordinary s final ∧
    (∀ a, ¬OwnsPhysical p s a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    (∀ a, (contextLoan s).Contains a ∨ (localLoan p s).Contains a ∨ (nodeLoan s).Contains a →
      (Discv5.Bucket.RISCV64.view p final).byteAt a = (Discv5.Bucket.RISCV64.view p s).byteAt a) ∧
    (final.regs.get? .x10 = some 0 → KnownTable p s final) := by
  obtain ⟨frame, _, _, _, _⟩ := checked_reference_universal entry run returned
  exact ⟨frame.stable.1, frame.stable.2, frame.outside,
    immutable_inputs entry checked_callees run returned,
    checked_zero_preserves_lookup entry run returned⟩


/-- Read and write observations are backed by ordinary, non-device memory. -/
theorem checked_data_ordinary {p : Placement} {s current : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base)
    (run : Replay base (link s) s trace current) :
    ∀ e ∈ trace,
      (∀ a n, e.read = some (a, n) → ∀ i < n, p.ordinary (p.physical (a + BitVec.ofNat 64 i))) ∧
      (∀ a n, e.write = some (a, n) → ∀ i < n, p.ordinary (p.physical (a + BitVec.ofNat 64 i))) := by
  obtain ⟨_, _, _, _, _, granted⟩ := checked_prefix_trace_granted entry run
  intro e seen
  obtain ⟨data, _⟩ := granted e seen
  constructor
  · intro a n observed i fits
    exact (entry.platform.readGrant _ ((data.1 a n observed i fits).1)).2
  · intro a n observed i fits
    exact (entry.platform.writeGrant _ ((data.2 a n observed i fits).1)).2

end Discv5.CandidateInsert.RISCV64
