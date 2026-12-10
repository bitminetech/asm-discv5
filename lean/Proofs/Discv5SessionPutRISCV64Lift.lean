import Models.Discv5SessionPutRISCV64Replay

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)

theorem Replay.append {base stop : Address} {s t u : Machine} {before after : List Access}
    (left : Replay base stop s before t) (right : Replay base stop t after u) :
    Replay base stop s (before ++ after) u := by
  induction left with
  | done => exact right
  | next running step _ ih => exact .next running step (ih right)

theorem Replay.split {base stop : Address} {s t : Machine} {trace : List Access}
    (run : Replay base stop s trace t) :
    ∀ n ≤ trace.length, ∃ u, Replay base stop s (trace.take n) u ∧ Replay base stop u (trace.drop n) t := by
  induction run with
  | done =>
    intro n bound
    have zero : n = 0 := by simpa using bound
    subst n
    exact ⟨_, .done _, .done _⟩
  | next running step after ih =>
    intro n bound
    cases n with
    | zero => exact ⟨_, .done _, .next running step after⟩
    | succ n =>
      simp only [List.length_cons] at bound
      obtain ⟨u, before, after⟩ := ih n (by omega)
      exact ⟨u, .next running step before, after⟩

theorem lift_copy {base stop : Address} {s t : Machine} {events : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires (copyTarget base) s events t)
    (away : ∀ e ∈ events, e.pc ≠ stop) : Replay base stop s (events.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired kept _ ih =>
    refine .next ?_ (.copy (.next site member pc fetched decoded retired kept (.done _)))
      (ih (fun e he => away e (List.mem_cons_of_mem _ he)))
    rw [pc]
    exact fun hit => away _ (List.mem_cons_self ..) (Option.some.inj hit)

end Discv5.SessionPut.RISCV64
