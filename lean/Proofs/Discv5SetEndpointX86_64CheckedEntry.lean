import Proofs.Discv5SetEndpointX86_64CheckedStore

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checked_entry_replay {g : Grants} {initial child childFinish current finish : Cpu}
    {full before events after : List Discv5.EntrySet.X86_64.Event}
    (rootEntry : Entry g initial)
    (entry : Discv5.EntrySet.X86_64.Entry g child)
    (done : Discv5.EntrySet.X86_64.Completed child childFinish full)
    (basePC : child.rip = entrySetTarget initial.rip)
    (childSP : child.regs.rsp = initial.regs.rsp - 80#64)
    (pre : Discv5.EntrySet.X86_64.Replay child.rip (Discv5.EntrySet.X86_64.continuation child) child before current)
    (run : Discv5.EntrySet.X86_64.Replay child.rip (Discv5.EntrySet.X86_64.continuation child) current events finish)
    (splitTrace : full = before ++ events ++ after) (finalLive : finish.ms = none)
    (finishCondition : StackCondition initial finish) :
    CheckedRun initial.rip (continuation initial) (StackCondition initial) current events.length finish := by
  induction run generalizing before with
  | done => exact .done _ finishCondition
  | @next state final tail i live away pc fetched rest ih =>
    have shape := entry_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) live
    have bound := entry_shape_bound rootEntry.stackLower childSP shape
    have fetched' : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) state = some (Discv5.EntrySet.X86_64.instructionAt i) := by simpa [basePC] using fetched
    have inChild := in_entry_of_fetch rootEntry fetched'
    have noCaller : fetch initial.rip state = none := no_caller_fetch rootEntry (fun h => caller_entry_apart rootEntry _ h inChild)
    have running : state.rip ≠ continuation initial := by
      intro eq
      exact rootEntry.returnOutside (entryCode initial) (by simp [codeRegions]) (eq ▸ inChild)
    have native : nativeFetch initial.rip state = some (Discv5.EntrySet.X86_64.instructionAt i) := by
      simp [nativeFetch,noCaller,Discv5.EntrySet.X86_64.nativeFetch,fetched']
    have condition : StackCondition initial state := ⟨fun _ => bound,fun h => (running h).elim⟩
    have one : Discv5.EntrySet.X86_64.Replay child.rip (Discv5.EntrySet.X86_64.continuation child) state
        [.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i))]
        (step (Discv5.EntrySet.X86_64.instructionAt i) state) := by
      simpa using Discv5.EntrySet.X86_64.Replay.next i live away pc fetched (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ [.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i))]) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finalLive finishCondition
    simpa using CheckedRun.next condition running (.step _ live native) rest'
  | @copy state mid final tail copied i site pc link native rest ih =>
    have live := entry_replay_start_live (Discv5.EntrySet.X86_64.Replay.copy i site pc link native rest) finalLive
    have shape := entry_prefix_shape entry done pre (by simpa [List.append_assoc] using splitTrace) live
    have sp : state.regs.rsp = initial.regs.rsp - 160#64 := by
      have childAt : state.regs.rsp = child.regs.rsp - 80#64 := by
        cases shape with
        | caller j pc' sp => exact (entry_site_ne_copy child.rip j (pc'.symm.trans pc)).elim
        | copy _ sp => exact sp
        | returned pc' sp => exact (entry_copy_away_from_return entry (pc.symm.trans pc')).elim
      rw [childAt,childSP]
      bv_decide
    have one : Discv5.EntrySet.X86_64.Replay child.rip (Discv5.EntrySet.X86_64.continuation child) state
        (copied.map Discv5.EntrySet.X86_64.Event.copy) mid := by
      simpa using Discv5.EntrySet.X86_64.Replay.copy i site pc link native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ copied.map Discv5.EntrySet.X86_64.Event.copy) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finalLive finishCondition
    have native' : Discv5.Copy.X86_64.Retires (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip))
        (Discv5.Copy.X86_64.continuation state) state copied mid := by simpa [basePC,pc] using native.1
    have clear := Discv5.EntrySet.X86_64.endpoint_replay_clear pre entry.directionClear
    have copyRun := checked_copy_retires rootEntry entry done (by simpa [List.append_assoc] using splitTrace)
      (.done state) native' (by simp) clear sp rest'.start
    simpa [List.length_append,List.length_map] using copyRun.append rest'

end Discv5.SetEndpoint.X86_64
