import Requirements.Discv5IPFitsX86_64
import Proofs.Discv5IPFitsX86_64Run

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem reference_result {g : Grants} {s t : Cpu} {trace : List Access}
    (entry : Entry g s) (run : Completed s t trace) : t.regs.rax = result s :=
  (completed_result entry run.1 run.2).1

theorem restored_nonvolatile {s t : Cpu} (restored : restoredRegisters s t) : Nonvolatile s t := by
  have a := restored 0 (by decide)
  have b := restored 1 (by decide)
  have c := restored 2 (by decide)
  have d := restored 3 (by decide)
  have e := restored 4 (by decide)
  have f := restored 5 (by decide)
  exact ⟨a, b, c, d, e, f⟩

theorem completed_frame {g : Grants} {s t : Cpu} {trace : List Access}
    (entry : Entry g s) (run : Completed s t trace) :
    t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧ PrivateFrame s t := by
  obtain ⟨_, sp, regs, memory, _, _⟩ := completed_result entry run.1 run.2
  exact ⟨sp, restored_nonvolatile regs, memory⟩

theorem completed_running {g : Grants} {s t : Cpu} {trace : List Access}
    (entry : Entry g s) (run : Completed s t trace) : t.ms = none := by
  obtain ⟨_, _, _, _, running, _⟩ := completed_result entry run.1 run.2
  exact running

theorem bounded_termination {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 236 * slots + 100 ∧
      (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
      ∀ u events, Replay s.rip (returnPC s) s events u → events.length ≤ trace.length := by
  obtain ⟨t, trace, run, returned, bound, unique, prefixes⟩ := terminating entry
  exact ⟨t, trace, ⟨run, returned⟩, bound, fun u events done => unique u events done.1 done.2, prefixes⟩

theorem public_result {a b : Cpu} (pub : PublicEq a b) : result a = result b := by
  have sameSlots : (List.ofFn (fun i : Fin slots => slot a i.val)) =
      (List.ofFn (fun i : Fin slots => slot b i.val)) := by
    exact congrArg List.ofFn (funext fun i => pub.slots i i.isLt)
  unfold result
  rw [pub.policy, pub.candidate, pub.bucket, pub.excluded, sameSlots]

theorem disclosure_result {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (pub : PublicEq a b)
    (left : Completed a af ta) (right : Completed b bf tb) : af.regs.rax = bf.regs.rax := by
  rw [reference_result ea left, reference_result eb right, public_result pub]

theorem disclosure_from_trace {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (pub : PublicEq a b)
    (left : Completed a af ta) (right : Completed b bf tb) (same : ta = tb) :
    ta = tb ∧ af.regs.rax = bf.regs.rax ∧ PrivateFrame a af ∧ PrivateFrame b bf :=
  ⟨same, disclosure_result ea eb pub left right, (completed_frame ea left).2.2, (completed_frame eb right).2.2⟩

theorem timing_from_trace (cost : Access → Nat) {ta tb : List Access} (same : ta = tb) :
    time cost ta = time cost tb := by rw [same]

theorem Replay.retirement {base stop : Val} {s t : Cpu} {trace : List Access}
    (run : Replay base stop s trace t) (n : Nat) (within : n < trace.length) :
    ∃ current next op head tail, head.length = n ∧ trace = head ++ trace[n] :: tail ∧
      Replay base stop s head current ∧ Replay base stop next tail t ∧
      current.ms = none ∧ current.rip ≠ stop ∧ fetch base current = some op ∧
      observe current op = trace[n] ∧ next = step op current := by
  induction run generalizing n with
  | done => simp at within
  | @next current final op tail live before fetched rest ih =>
    cases n with
    | zero =>
      exact ⟨current, step op current, op, [], tail, rfl, rfl, .done _, rest,
        live, before, fetched, rfl, rfl⟩
    | succ n =>
      have fits : n < tail.length := by simpa using within
      obtain ⟨c, u, i, head, later, size, contents, first, last, active, away, decoded, event, stepped⟩ := ih n fits
      refine ⟨c, u, i, observe current op :: head, later, ?_, ?_, .next live before fetched first,
        last, active, away, decoded, ?_, stepped⟩
      · simp [size]
      · simp only [List.getElem_cons_succ, List.cons_append]
        exact congrArg (List.cons (observe current op)) contents
      · simpa only [List.getElem_cons_succ] using event

theorem retirement_exists {s t : Cpu} {trace : List Access} (run : Completed s t trace)
    (n : Nat) (within : n < trace.length) :
    ∃ current next op, Retirement s t trace n within current next op := by
  obtain ⟨current, next, op, head, tail, length, events, first, last, live, away, decoded, event, stepped⟩ :=
    run.1.retirement n within
  exact ⟨current, next, op, head, tail, length, events, first, last, live, away, decoded, event, stepped⟩

end Discv5.IPFits.X86_64
