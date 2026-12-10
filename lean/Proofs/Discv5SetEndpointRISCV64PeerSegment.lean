import Proofs.Discv5SetEndpointRISCV64ExactTrace
import Proofs.Discv5SetEndpointRISCV64ChildStack

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

def PeerSegment (base stop peer : Address) (byte : BitVec 8) (s t : Machine) (trace : List Event) : Prop :=
  ∀ n u, n ≤ trace.length → NativeRun stop s n u →
    ObservedNativeRun base stop (patchRAM u peer byte) (trace.drop n) (patchRAM t peer byte)

theorem PeerSegment.single {base stop peer : Address} {byte : BitVec 8}
    {s t : Machine} {e : Event} (step : NativeObservation base s e t)
    (inside : s.regs.get? .PC ≠ some stop)
    (patched : NativeObservation base (patchRAM s peer byte) e (patchRAM t peer byte)) :
    PeerSegment base stop peer byte s t [e] := by
  intro n u fit part
  cases part with
  | done => exact .next inside patched (.done _)
  | @next before after final k _ actual tail =>
    have zero : k = 0 := by simp at fit; omega
    subst k
    have same := step.step.deterministic actual
    subst after
    cases tail with | done => exact .done _

theorem PeerSegment.append {base stop peer : Address} {byte : BitVec 8}
    {s t u : Machine} {head tail : List Event}
    (actual : NativeRun stop s head.length t)
    (left : PeerSegment base stop peer byte s t head)
    (right : PeerSegment base stop peer byte t u tail) :
    PeerSegment base stop peer byte s u (head ++ tail) := by
  intro n middle fit part
  by_cases cut : n ≤ head.length
  · rw [List.drop_append,show n - head.length = 0 by omega,List.drop_zero]
    exact (left n middle cut part).append (right 0 t (by omega) (.done _))
  · obtain ⟨boundary,first,after⟩ := part.splitAt head.length (by omega)
    have same := actual.same_length first
    subst boundary
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
    exact right _ middle (by simp at fit; omega) after

private theorem store_retires_split {base : Address} {s t : Machine}
    {trace : List Discv5.StoreBE.RISCV64.Access} (run : Discv5.StoreBE.RISCV64.Retires base s trace t)
    (n : Nat) (fit : n ≤ trace.length) :
    ∃ u, Discv5.StoreBE.RISCV64.Retires base s (trace.take n) u ∧
      Discv5.StoreBE.RISCV64.Retires base u (trace.drop n) t := by
  induction run generalizing n with
  | done =>
    cases n <;> exact ⟨_,.done _,.done _⟩
  | next site member pc fetched decoded retired kept rest ih =>
    cases n with
    | zero => exact ⟨_,.done _,.next site member pc fetched decoded retired kept rest⟩
    | succ n =>
      obtain ⟨u,first,last⟩ := ih n (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using fit)
      exact ⟨u,.next site member pc fetched decoded retired kept first,last⟩

theorem store_cut {p : Placement} {initial s t : Machine} {base peer : Address} {byte : BitVec 8}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (entry : Entry p initial base)
    (call : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s trace t)
    (patch : ∀ mid before after,
      Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s before mid →
      Discv5.StoreBE.RISCV64.Retires (storeBEPC base) mid after t → trace = before ++ after →
      Discv5.StoreBE.RISCV64.Retires (storeBEPC base) (patchRAM mid peer byte) after (patchRAM t peer byte)) :
    PeerSegment base (link initial) peer byte s t (trace.map Event.storeBE) := by
  intro n middle fit part
  simp only [List.length_map] at fit
  obtain ⟨u,first,last⟩ := store_retires_split call n fit
  have actual := store_guarded (store_away entry) first
  rw [List.length_take,Nat.min_eq_left fit] at actual
  have same := actual.same_length part
  subst u
  rw [←List.map_drop]
  exact store_exact_observations entry (patch middle _ _ first last (List.take_append_drop n trace).symm)

end Discv5.SetEndpoint.RISCV64
