import Proofs.Discv5RequestMatchX86_64Restore
import Proofs.Discv5RequestMatchX86_64Scan

import Requirements.Discv5RequestMatchX86_64

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096

def fullTrace (s : Cpu) : List Access :=
  prepareTrace s ++ scanTrace s 0 slotCount ++ restoreTrace s

private theorem blend_length (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    (blend base sites reads).length = sites.length := by
  induction sites generalizing reads with
  | nil => rfl
  | cons i sites ih =>
    unfold blend
    split <;> simp [ih]

private theorem guard_bound (s : Cpu) (i : Nat) : (guardTrace s i).length ≤ 7 := by
  unfold guardTrace
  split
  · split <;> simp
  · simp

private theorem probe_bound (s : Cpu) (i : Nat) : (probeTrace s i).length ≤ 609 := by
  unfold probeTrace
  have guards := guard_bound s i
  have count : (Discv5.Model.ByteEqual.X86_64.callSites 32).length = 295 := by decide
  split
  · split
    · simp only [nodeTrace, endpointTrace, compareEvents, blend_length, count,
        List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [nodeTrace, compareEvents, blend_length, count,
        List.length_append, List.length_cons, List.length_nil]
      omega
  · simp only [List.append_nil]
    omega

private theorem scan_bound (s : Cpu) (i n : Nat) : (scanTrace s i n).length ≤ 612 * n + 1 := by
  induction n generalizing i with
  | zero => simp [scanTrace]
  | succ n ih =>
    unfold scanTrace
    have probe := probe_bound s i
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have later := ih (i + 1)
      omega

theorem trace_bound (s : Cpu) : (fullTrace s).length ≤ 19607 := by
  have prep : (prepareTrace s).length = 14 := rfl
  have tail : (restoreTrace s).length = 8 := rfl
  have scan := scan_bound s 0 slotCount
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  change (scanTrace s 0 slotCount).length ≤ 19585 at scan
  omega

structure Verified (s t : Cpu) : Prop where
  completed : Completed s t (fullTrace s)
  result : t.regs.rax = resultAddress s
  abi : ABI s t
  frame : Frame s t.mem

theorem verified {a : Authority} {s : Cpu} (callee : CheckedCompare) (entry : Entry a s) :
    ∃ t, Verified s t := by
  obtain ⟨start, prefixRun, ready⟩ := prepare entry
  obtain ⟨before, body, exit, sp, value⟩ := scan callee entry 31 0 start (by decide) ready
  obtain ⟨last, tail, returned, stack, result, state, stays, frame⟩ := restore entry exit sp
  obtain ⟨rbx, rbp, r12, r13, r14, r15⟩ := state
  refine ⟨last, ⟨(prefixRun.append body).append tail, returned⟩, result.trans value,
    ⟨returned, stack, rbx, rbp, r12, r13, r14, r15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, frame⟩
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

end Discv5.RequestMatch.X86_64
