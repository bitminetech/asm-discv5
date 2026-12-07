import Proofs.Discv5MsgFinishX86_64Grants
import Proofs.Discv5MsgFinishX86_64Reference

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem Replay.first_unique {base stop : Address} {s a b : Cpu} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.rip = stop) (rb : b.rip = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside ra)
  | next _ outside fetched _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest ra rb
      exact ⟨rfl, rfl⟩

theorem Replay.prefix_bound {base stop : Address} {s a b : Cpu} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (rb : b.rip = stop) : x.length ≤ y.length := by
  induction left generalizing b y with
  | done => simp
  | next _ outside fetched _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using ih rest rb

def fullTrace (s : Cpu) (headerTrace : List RLPHeader.X86_64.Access) : List Access :=
  prepareTrace s ++ (callEvent s 20 :: headerTrace.map adaptHeader) ++
    [event s.rip 21, event s.rip 22, event s.rip 23] ++
    (callEvent s 24 :: copyTrace s) ++ countTrace s ++ restoreTrace s

structure Execution (g : Authority) (s t : Cpu) (trace : List Access) : Prop where
  completed : Completed s t trace
  abi : Preserves s t
  memory : t.mem = outputMemory s
  frame : GlobalFrame s t
  allowed : ∀ e ∈ trace, Granted g s e
  bounded : trace.length ≤ 1400
  headerRun : ∃ u v events, HeaderReady s u ∧ RLPHeader.X86_64.Entry g (headerInput s u) ∧
    RLPHeader.X86_64.Completed (headerInput s u) v events ∧ trace = fullTrace s events

theorem execute (head : CheckedHeader) (copy : CheckedCopy) {g : Authority} {s : Cpu} (entry : Entry g s) :
    ∃ t trace, Execution g s t trace := by
  obtain ⟨a, before, ready⟩ := prepare entry
  obtain ⟨b, headerTrace, headerEntry, headerDone, headerRun, after, headerBound⟩ := call_header head entry ready
  obtain ⟨c, setArgs, args⟩ := prepare_copy entry after
  obtain ⟨d, copyEntry, copyDone, copied, copyComplete⟩ := call_copy copy entry args
  obtain ⟨e, count, counted⟩ := set_count entry copyComplete
  obtain ⟨t, tail, returned, sp, _, kept, ambientEq, frame, memory⟩ := restore entry counted.cursor counted.sp
  have context : ContextState t = ContextState s := ambientEq
  have live : t.ms = none := (congrArg Cpu.ms context).trans entry.running
  refine ⟨t, fullTrace s headerTrace, ⟨⟨(((((before.append headerRun).append setArgs).append copied).append count).append tail),
    returned, live⟩, ⟨sp, context, kept⟩, memory.trans counted.memory, (fun p out stk => frame p stk out), ?_, ?_,
    ⟨a, b, headerTrace, ready, headerEntry, headerDone, rfl⟩⟩⟩
  · intro ev seen
    simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with (((((start | headCall | inHeader) | copyArgs) | copyCall | inCopy) | inCount) | endOps)
    · exact prepare_granted entry ev start
    · subst ev
      exact call_granted entry 20 (.inl rfl)
    · obtain ⟨ev, inTrace, rfl⟩ := List.mem_map.mp inHeader
      exact header_granted head entry ready headerEntry headerDone ev inTrace
    · rcases copyArgs with rfl | rfl | rfl <;> exact event_granted entry _
    · subst ev
      exact call_granted entry 24 (.inr rfl)
    · exact copy_granted copy entry args copyEntry copyDone ev inCopy
    · exact count_granted entry ev inCount
    · exact restore_granted entry ev endOps
  · have capacity := output_capacity entry
    change 24 + 1 + (header (length s)).length + (length s).toNat ≤ 1304 at capacity
    simp only [fullTrace, prepareTrace, prologueTrace, restoreTrace, countTrace, copyTrace,
      Copy.X86_64.callTrace, Copy.X86_64.copyTrace, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    omega

theorem execution_of_completed (head : CheckedHeader) (copy : CheckedCopy)
    {g : Authority} {s t : Cpu} {trace : List Access} (entry : Entry g s) (completed : Completed s t trace) :
    Execution g s t trace := by
  obtain ⟨other, events, native⟩ := execute head copy entry
  obtain ⟨rfl, rfl⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact native

end Discv5.MsgFinish.X86_64
