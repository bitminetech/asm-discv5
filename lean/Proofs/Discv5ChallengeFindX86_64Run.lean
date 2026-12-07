import Proofs.Discv5ChallengeFindX86_64Restore
import Proofs.Discv5ChallengeFindX86_64Scan
import Requirements.Discv5ChallengeFindX86_64

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096

def fullTrace (s : Cpu) : List Access :=
  prepareTrace s ++ scanTrace s slotCount 0 none ++ restoreTrace s

private theorem blend_length (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    (blend base sites reads).length = sites.length := by
  induction sites generalizing reads with
  | nil => rfl
  | cons i sites ih =>
    unfold blend
    split <;> simp [ih]

private theorem round_bound (s : Cpu) (i : Nat) (spare : Spare) : (roundTrace s i spare).length ≤ 621 := by
  have expire : (expiryTrace s i).length ≤ 8 := by
    unfold expiryTrace
    split
    · simp
    · split <;> simp
  have compare : (matchTrace s i).length ≤ 604 := by
    have count : (Discv5.Model.ByteEqual.X86_64.callSites 32).length = 295 := by decide
    unfold matchTrace
    split
    · split <;> simp [idTrace, endpointTrace, compareEvents, blend_length, count]
    · simp [idTrace, compareEvents, blend_length, count]
  have occupied : (occupiedTrace s i spare).length ≤ 9 := by
    unfold occupiedTrace
    cases spare with
    | none => simp
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp only
      split
      · simp
      · unfold rankingTrace
        split <;> simp
  have free : (freeTrace s spare).length ≤ 5 := by
    unfold freeTrace
    cases spare with
    | none => simp
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp only
      split <;> simp
  unfold roundTrace
  split
  · split <;> simp only [List.length_append, List.length_nil] <;> omega
  · simp only [List.length_append]
    omega

private theorem scan_bound (s : Cpu) (n i : Nat) (spare : Spare) :
    (scanTrace s n i spare).length ≤ 624 * n + 4 := by
  induction n generalizing i spare with
  | zero =>
    unfold scanTrace choiceTrace
    split <;> simp
  | succ n ih =>
    unfold scanTrace
    have round := round_bound s i spare
    split
    · simp only [List.length_append, List.length_nil]
      omega
    · simp only [List.length_append, show (advanceTrace s).length = 3 from rfl]
      have tail := ih (i + 1) (remember spare i (currentSent s i))
      omega

theorem trace_bound (s : Cpu) : (fullTrace s).length ≤ 19998 := by
  have prep : (prepareTrace s).length = 18 := rfl
  have tail : (restoreTrace s).length = 8 := rfl
  have scan := scan_bound s slotCount 0 none
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  unfold slotCount at scan ⊢
  omega

structure Verified (s t : Cpu) : Prop where
  completed : Completed s t (fullTrace s)
  result : t.regs.rax = resultAddress s
  abi : ABI s t
  frame : Frame s t.mem
  sent : ∀ i < slotCount, t.mem.readSize .q (sentAddress s i) = resultingSent s i

theorem verified {a : Authority} {s : Cpu} (callee : CheckedCompare) (entry : Entry a s) :
    ∃ t, Verified s t := by
  obtain ⟨start, prefixRun, ready, spare, initialMem⟩ := prepare entry
  have empty : SpareOK s start 0 none := ⟨spare, by simp, by simp⟩
  have sent : SentMatches s start.mem [] := fun i hi => by simpa using initialMem i hi
  obtain ⟨before, body, exit, sp, value, finalMem⟩ :=
    scan callee entry slotCount 0 start none [] (by simp) (by simp) sent empty ready
  obtain ⟨last, tail, returned, stack, result, state, stays, frame, unchanged⟩ := restore entry exit sp
  have written : ∀ i < slotCount, last.mem.readSize .q (sentAddress s i) = resultingSent s i := by
    intro i hi
    rw [unchanged]
    exact finalMem i hi
  obtain ⟨rbx, rbp, r12, r13, r14, r15⟩ := state
  refine ⟨last, ⟨(prefixRun.append body).append tail, returned⟩, result.trans value,
    ⟨returned, stack, rbx, rbp, r12, r13, r14, r15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, frame, written⟩
  · have h := congrArg Cpu.ms stays
    exact h
  · have h := congrArg (fun c : Cpu => c.flags.df) stays
    exact h
  · have h := congrArg Cpu.xmm stays
    exact h
  · have h := congrArg Cpu.mmx stays
    exact h
  · have h := congrArg Cpu.mxcsr stays
    exact h
  · have h := congrArg Cpu.fsBase stays
    exact h
  · have h := congrArg Cpu.gsBase stays
    exact h
  · have h := congrArg (fun c : Cpu => c.oracle.bits) stays
    exact h

theorem Replay.prefix {base stop : Address} {s t u : Cpu} {events head : List Access}
    (complete : Replay base stop s events t) (returned : t.rip = stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact (before returned).elim
  | next running inside op rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next running inside op rest⟩
    | next _ _ op' rest' =>
      cases Option.some.inj (op.symm.trans op')
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem Replay.unique {base stop : Address} {s t u : Cpu} {events alternate : List Access}
    (a : Replay base stop s events t) (b : Replay base stop s alternate u)
    (left : t.rip = stop) (right : u.rip = stop) :
    t = u ∧ events = alternate := by
  obtain ⟨tail, traceEq, suffix⟩ := a.prefix left b
  cases suffix with
  | done => exact ⟨rfl, by simpa using traceEq⟩
  | next _ inside _ _ => exact (inside right).elim

theorem verified_completed {a : Authority} {s t : Cpu} {events : List Access}
    (callee : CheckedCompare) (entry : Entry a s) (run : Completed s t events) :
    Verified s t ∧ events = fullTrace s := by
  obtain ⟨expected, witness⟩ := verified callee entry
  obtain ⟨rfl, traceEq⟩ := run.1.unique witness.completed.1 run.2 witness.completed.2
  exact ⟨witness, traceEq⟩

end Discv5.ChallengeFind.X86_64
