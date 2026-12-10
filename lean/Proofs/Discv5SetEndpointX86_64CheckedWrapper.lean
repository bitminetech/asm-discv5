import Proofs.Discv5SetEndpointX86_64CheckedEntry

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checked_wrapper_replay {g : Grants} {initial final current finish : Cpu}
    {full before events after : List Event}
    (entry : Entry g initial) (done : Completed g initial final full)
    (pre : Replay g initial.rip (continuation initial) initial before current)
    (run : Replay g initial.rip (continuation initial) current events finish)
    (splitTrace : full = before ++ events ++ after) (finalLive : finish.ms = none) :
    CheckedRun initial.rip (continuation initial) (StackCondition initial) current events.length finish := by
  induction run generalizing before with
  | done =>
    have shape := wrapper_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) finalLive
    exact .done _ (wrapper_shape_condition entry.stackLower (wrapper_site_away_from_return entry)
      (wrapper_entry_away_from_return entry) (wrapper_store_away_from_return entry) shape)
  | @next state finish tail i live running pc fetched rest ih =>
    have shape := wrapper_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) live
    have condition := wrapper_shape_condition entry.stackLower (wrapper_site_away_from_return entry)
      (wrapper_entry_away_from_return entry) (wrapper_store_away_from_return entry) shape
    have native : nativeFetch initial.rip state = some (instructionAt i) := by simp [nativeFetch,fetched]
    have one : Replay g initial.rip (continuation initial) state [.caller (observe state (instructionAt i))]
        (step (instructionAt i) state) := by simpa using Replay.next i live running pc fetched (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ [.caller (observe state (instructionAt i))]) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finalLive
    simpa using CheckedRun.next condition running (.step _ live native) rest'
  | @entrySet state mid finish tail child i site pc link ready native rest ih =>
    have shape := wrapper_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) ready.live
    have childSP : state.regs.rsp = initial.regs.rsp - 80#64 := by
      cases shape with
      | caller j pc' sp => exact (wrapper_site_ne_entry initial.rip j (pc'.symm.trans pc)).elim
      | entry _ sp => exact sp
      | store pc' sp => exact (wrapper_targets_distinct initial.rip (pc.symm.trans pc')).elim
      | returned pc' sp => exact (wrapper_entry_away_from_return entry (pc.symm.trans pc')).elim
    have one : Replay g initial.rip (continuation initial) state (child.map Event.entrySet) mid := by
      simpa using Replay.entrySet i site pc link ready native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ child.map Event.entrySet) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finalLive
    have nested := checked_entry_replay (after := []) entry ready native pc childSP (.done state) native.1
      (by simp) native.2.2 rest'.start
    simpa [List.length_append,List.length_map] using nested.append rest'
  | @storeBE state mid finish tail child pc link ready native rest ih =>
    have shape := wrapper_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) ready.running
    have childSP : state.regs.rsp = initial.regs.rsp - 80#64 := by
      cases shape with
      | caller j pc' sp => exact (wrapper_site_ne_store initial.rip j (pc'.symm.trans pc)).elim
      | entry pc' sp => exact (wrapper_targets_distinct initial.rip (pc'.symm.trans pc)).elim
      | store _ sp => exact sp
      | returned pc' sp => exact (wrapper_store_away_from_return entry (pc.symm.trans pc')).elim
    have one : Replay g initial.rip (continuation initial) state (child.map Event.storeBE) mid := by
      simpa using Replay.storeBE pc link ready native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ child.map Event.storeBE) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finalLive
    have nested := checked_store_retires entry ready native (.stop state) native.retires (by simp) childSP rest'.start
    simpa [List.length_append,List.length_map] using nested.append rest'

theorem completed_stack_condition {g : Grants} {initial final mid : Cpu} {events : List Event} {n : Nat}
    (entry : Entry g initial) (done : Completed g initial final events)
    (prior : NativeRun initial.rip (continuation initial) initial n mid) : StackCondition initial mid := by
  have run := checked_wrapper_replay (after := []) entry done (.done initial) done.1 (by simp) done.2.2
  exact run.prefix prior done.2.1

end Discv5.SetEndpoint.X86_64
