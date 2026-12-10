import Proofs.Discv5SetEndpointRISCV64StackGeometry

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

theorem copy_retires_stack {base : Address} {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base s trace t) : t.regs.get? .x2 = s.regs.get? .x2 := by
  induction run with
  | done => rfl
  | next site member pc fetched decoded retired kept rest ih =>
    exact ih.trans (kept.protectedRegisters .x2 rfl)

theorem store_retires_stack {base : Address} {s t : Machine} {trace : List Discv5.StoreBE.RISCV64.Access}
    (run : Discv5.StoreBE.RISCV64.Retires base s trace t) : t.regs.get? .x2 = s.regs.get? .x2 := by
  induction run with
  | done => rfl
  | next site member pc fetched decoded retired kept rest ih =>
    exact ih.trans (kept.protectedRegisters .x2 rfl)

theorem copy_native_prefix_stack {base stop : Address} {s t u : Machine} {trace : List Discv5.Copy.RISCV64.Access} {n : Nat}
    (run : Discv5.Copy.RISCV64.Retires base s trace t)
    (part : NativeRun stop s n u) (bound : n ≤ trace.length) :
    u.regs.get? .x2 = s.regs.get? .x2 := by
  induction run generalizing n u with
  | done =>
    cases part with
    | done => rfl
    | next away step tail => simp at bound
  | next site member pc fetched decoded retired kept rest ih =>
    cases part with
    | done => rfl
    | next away step tail =>
      have converted := copy_native (Discv5.Copy.RISCV64.Retires.next site member pc fetched decoded retired kept (.done _))
      cases converted with
      | next actual following =>
        cases following
        have same := actual.deterministic step
        cases same
        have result := ih tail (by simp only [List.length_cons] at bound; omega)
        exact result.trans (kept.protectedRegisters .x2 rfl)

theorem store_native_prefix_stack {base stop : Address} {s t u : Machine} {trace : List Discv5.StoreBE.RISCV64.Access} {n : Nat}
    (run : Discv5.StoreBE.RISCV64.Retires base s trace t)
    (part : NativeRun stop s n u) (bound : n ≤ trace.length) :
    u.regs.get? .x2 = s.regs.get? .x2 := by
  induction run generalizing n u with
  | done =>
    cases part with
    | done => rfl
    | next away step tail => simp at bound
  | next site member pc fetched decoded retired kept rest ih =>
    cases part with
    | done => rfl
    | next away step tail =>
      have converted := store_native (Discv5.StoreBE.RISCV64.Retires.next site member pc fetched decoded retired kept (.done _))
      cases converted with
      | next actual following =>
        cases following
        have same := actual.deterministic step
        cases same
        have result := ih tail (by simp only [List.length_cons] at bound; omega)
        exact result.trans (kept.protectedRegisters .x2 rfl)

theorem NativeRun.same_length {stop : Address} {s t u : Machine} {n : Nat}
    (left : NativeRun stop s n t) (right : NativeRun stop s n u) : t = u := by
  induction left generalizing u with
  | done => cases right with | done => rfl
  | next away step rest ih =>
    cases right with
    | next away' step' tail =>
      have same := step.deterministic step'
      cases same
      exact ih tail

theorem prologue_native_prefix_stack {p : Discv5.Bucket.RISCV64.Placement} {s u : Machine}
    {base : Address} {n : Nat} (entry : Entry p s base)
    (part : NativeRun (Discv5.LogDistance.RISCV64.link s) s n u) (bound : n ≤ 14) :
    (n = 0 ∧ u.regs.get? .x2 = s.regs.get? .x2) ∨
    (0 < n ∧ u.regs.get? .x2 = some (localStack s).base) := by
  by_cases zero : n = 0
  · subst n
    cases part with
    | done => exact .inl ⟨rfl,rfl⟩
  · have positive : 0 < n := by omega
    obtain ⟨trace,path,count⟩ := spills_count entry (n-1) (by omega)
    have sameCount : trace.length = n := by omega
    have native := path.guarded entry
    rw [sameCount] at native
    have same := native.same_length part
    cases same
    exact .inr ⟨positive,push_sp p s base (n-1)⟩

end Discv5.SetEndpoint.RISCV64
