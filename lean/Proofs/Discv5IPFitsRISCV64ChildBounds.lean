import Proofs.Discv5IPFitsRISCV64Disclosure

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

theorem lan_child_bound {place : Discv5.IPLAN.RISCV64.Placement} {s t : Machine}
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (entry : Discv5.IPLAN.RISCV64.Entry place s)
    (run : Discv5.IPLAN.RISCV64.Completed s t trace) : trace.length ≤ 33 := by
  obtain ⟨_, _, _, _, _, partialBound⟩ := RISCV64.discv5_ip_lan.equal.termination place s entry
  exact partialBound t trace run.1

theorem prefix_child_bound {mapping : LinuxMapping} {s t : Machine}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (entry : Discv5.Requirements.PrefixEqual.RISCV64.Entry mapping s)
    (bits : Discv5.Requirements.PrefixEqual.RISCV64.bits s ≤ 128)
    (run : Discv5.Requirements.PrefixEqual.RISCV64.Completed s t trace) : trace.length ≤ 156 := by
  have bound := (RISCV64.discv5_prefix_equal.equal.termination mapping s entry).2 t trace run.1
  have quotient : Discv5.Requirements.PrefixEqual.RISCV64.bits s / 8 ≤ 16 := by omega
  unfold Discv5.Requirements.PrefixEqual.RISCV64.retirementBudget at bound
  split at bound <;> omega


theorem lan_child_reads {p : Discv5.Bucket.RISCV64.Placement} {initial u t : Machine} {base : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (parent : Entry p initial base) (child : Discv5.IPLAN.RISCV64.Entry (lanPlacement p u) u)
    (loan : ∀ a, (Discv5.IPLAN.RISCV64.input (Discv5.IPLAN.RISCV64.endpoint u)).Contains a → InputData p initial a)
    (run : Discv5.IPLAN.RISCV64.Completed u t trace) :
    ∀ event ∈ trace, ∀ a w, event.read = some (a, w) →
      (w = 1 ∨ w = 8) ∧ (w = 8 → a.toNat % 8 = 0) ∧
      ∀ i < w, InputData p initial (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i) := by
  have grants := (RISCV64.discv5_ip_lan.equal.memorySafety (lanPlacement p u) u t trace child run).1
  intro event member a w read
  obtain ⟨width, aligned, spans⟩ := (grants event member).2 a w read
  refine ⟨width, aligned, ?_⟩
  intro i fit
  have allowed := loan _ (spans i fit).1
  exact ⟨allowed, parent.platform.readGrant _ (.inl allowed)⟩

theorem prefix_child_reads {p : Discv5.Bucket.RISCV64.Placement} {initial u t : Machine} {base : Address}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (parent : Entry p initial base)
    (child : Discv5.Requirements.PrefixEqual.RISCV64.Entry (Discv5.Bucket.RISCV64.view p u) u)
    (loan : ∀ a, Discv5.Requirements.PrefixEqual.RISCV64.DataAuthorized u a → InputData p initial a)
    (run : Discv5.Requirements.PrefixEqual.RISCV64.Completed u t trace) :
    ∀ event ∈ trace, ∀ a, event.data = some a → InputData p initial a ∧ p.readable a := by
  have grants := ((RISCV64.discv5_prefix_equal.equal.memorySafety (Discv5.Bucket.RISCV64.view p u) u child).2 t trace run).2.1
  intro event member a read
  have belongs : a ∈ trace.filterMap Discv5.Model.PrefixEqual.RISCV64.Observation.data := List.mem_filterMap.mpr ⟨event, member, read⟩
  have allowed := loan a (grants a belongs).1
  exact ⟨allowed, parent.platform.readGrant _ (.inl allowed)⟩

end Discv5.IPFits.RISCV64
