import Proofs.Discv5NodeAddX86_64StackMachine
import Proofs.Discv5NodeAddX86_64ReturnLive

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem execution_stack {g : Grants} {s u t : Cpu} {past future : List Access}
    (entry : Entry g s enr) (before : Replay s.rip (continuation s) s past u)
    (run : Replay s.rip (continuation s) u future t) (start : FrameProgress s u)
    (last : prefixStackSafe s t) (lastLive : t.ms = none) (df : u.flags.df = false) :
    StackSegment s.rip (continuation s) (prefixStackSafe s) u future t := by
  induction run generalizing past with
  | done => exact .done last
  | @next u t i tail running inside fetched rest ih =>
    rcases start with ⟨returned, _⟩ | ⟨site, member, current⟩
    · exact False.elim (inside returned)
    have relative : u.rip - s.rip = site.pc.offset := by
      rw [current.1, BitVec.add_comm, BitVec.add_sub_cancel]
    have equal : i = site.instruction := by
      apply Option.some.inj
      rw [← fetched, linked_fetch_frozen entry before, relative, stack_graph_decoding _ member]
    subst i
    have retired : (step site.instruction u).ms = none := by
      cases rest with
      | done => exact lastLive
      | next ready _ _ _ => exact ready
    have after := transfer_stack_frame entry member current before fetched running inside df retired
    have upTo := before.append (.next running inside fetched (.done _))
    have supported := linked_fetch_supported _ _ _ fetched
    have direction : (step site.instruction u).flags.df = false :=
      (congrArg (fun x => x.2.2.1) (supported_platform u _ supported running df)).trans df
    exact .next (prefix_stack_at_depth entry (frame_graph_depth member) current.2.1 inside)
      running inside fetched (ih upTo after last lastLive direction)

theorem native_prefix_stack {g : Grants} {s u : Cpu} {pre : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s pre u) :
    prefixStackSafe s u := by
  obtain ⟨t, trace, complete, _, _⟩ := native_termination_equal g s enr entry
  have abi := native_abi_equal g s t enr trace entry complete
  have last : prefixStackSafe s t := by
    unfold prefixStackSafe
    rw [if_pos abi.1]
    exact abi.2.1
  have start : FrameProgress s s := by
    refine Or.inr ⟨_, frame_graph_start, ?_⟩
    simp [ExecutingFrame]
  exact (execution_stack entry (.done _) complete.1 start last abi.2.2.2.2 entry.directionClear)
    |>.completedPrefix complete.2 run

theorem native_memory_safety_equal : requirements.memorySafety := by
  intro g s u enr pre entry run
  exact ⟨native_prefix_stack entry run, native_prefix_granted entry run,
    fun _ => native_prefix_write_frame entry run, native_next_granted entry run⟩

end Discv5.NodeAdd.X86_64
