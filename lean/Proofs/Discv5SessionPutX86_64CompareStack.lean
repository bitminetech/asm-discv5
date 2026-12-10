import Proofs.Discv5SessionPutX86_64StackQuiet
namespace Discv5.Model.ByteEqual.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false

theorem put_nonreturn_quiet : ∀ site : Fin 14, site.val ≠ 13 →
    Discv5.SessionPut.X86_64.stackChanging (instructionAt site) = false := by decide +kernel

theorem put_nonreturn_member (site : Fin 14) : instructionAt site ∈ instructions := by
  unfold instructionAt
  rw [getElem!_pos instructions site.val (by simpa [instructions] using site.isLt)]
  exact List.getElem_mem (by simpa [instructions] using site.isLt)

theorem put_replay_stack {base : Address} {s t : Cpu} {sites : List (Fin 14)}
    (run : Replay base s sites t) (noReturn : ∀ site ∈ sites, site.val ≠ 13) :
    t.regs.rsp = s.regs.rsp := by
  induction run with
  | done => rfl
  | @next current final tail site here live fetched rest ih =>
    have quiet := put_nonreturn_quiet site (noReturn site (List.mem_cons_self ..))
    have same : (retire site current).regs.rsp = current.regs.rsp :=
      Discv5.SessionPut.X86_64.equal_quiet_stack current live (put_nonreturn_member site) quiet
    have later : ∀ site ∈ tail, site.val ≠ 13 := fun site h => noReturn site (List.mem_cons_of_mem _ h)
    exact (ih later).trans same

theorem put_call_final_site : (callSites 32).getLast? = some 13 := by decide +kernel

theorem put_call_prefix_no_return : ((callSites 32).dropLast).all (fun site => site.val != 13) = true := by decide +kernel

theorem put_call_prefix_stack {base : Address} {s t : Cpu} {n : Nat}
    (run : Replay base s ((callSites 32).take n) t) (short : n < (callSites 32).length) :
    t.regs.rsp = s.regs.rsp := by
  apply put_replay_stack run
  have split : callSites 32 = (callSites 32).dropLast ++ [13] := by decide +kernel
  have width : (callSites 32).dropLast.length = (callSites 32).length - 1 := by simp
  have inside : n ≤ (callSites 32).dropLast.length := by omega
  intro site member
  have appears : site ∈ (callSites 32).dropLast := by
    apply List.mem_of_mem_take
    rw [split, List.take_append_of_le_length inside] at member
    exact member
  have good := List.all_eq_true.mp put_call_prefix_no_return site appears
  simpa using good


theorem Replay.take_put {base : Address} {s t : Cpu} {sites : List (Fin 14)}
    (run : Replay base s sites t) : ∀ n ≤ sites.length, ∃ u,
      Replay base s (sites.take n) u ∧ Replay base u (sites.drop n) t := by
  intro n bound
  induction run generalizing n with
  | done s =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨s, .done _, .done _⟩
  | @next u t rest site here live fetched tail ih =>
    cases n with
    | zero => exact ⟨u, .done _, by simpa using Replay.next site here live fetched tail⟩
    | succ n =>
      have small : n ≤ rest.length := by simpa using bound
      obtain ⟨mid, before, after⟩ := ih n small
      exact ⟨mid, by simpa using Replay.next site here live fetched before, by simpa using after⟩

theorem put_checked_compare_prefix_stack (initial : Cpu) (loaded : ImageLoaded initial.rip initial.mem)
    (running : initial.ms = none) (loopCanonical : canonical (initial.rip + 5#64) = true)
    (exitCanonical : canonical (initial.rip + 29#64) = true)
    (count : initial.regs.rdx = 32#64) :
    ∀ n < (callSites 32).length, ∃ u, Replay initial.rip initial ((callSites 32).take n) u ∧
      u.regs.rsp = initial.regs.rsp := by
  have whole := replay initial loaded running loopCanonical exitCanonical
  rw [count] at whole
  change Replay initial.rip initial (callSites 32) (executeCall initial) at whole
  intro n short
  obtain ⟨u, before, after⟩ := whole.take_put n (by omega)
  exact ⟨u, before, put_call_prefix_stack before short⟩

end Discv5.Model.ByteEqual.X86_64
