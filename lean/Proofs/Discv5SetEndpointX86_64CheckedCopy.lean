import Proofs.Discv5SetEndpointX86_64CheckedRun

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem checked_copy_retires {g : Grants} {initial entryStart entryFinish copyStart current finish : Cpu}
    {entryEvents before after : List Discv5.EntrySet.X86_64.Event}
    {copied pre remaining : List Discv5.Copy.X86_64.Observation} {stop : Val}
    (rootEntry : Entry g initial)
    (entry : Discv5.EntrySet.X86_64.Entry g entryStart)
    (done : Discv5.EntrySet.X86_64.Completed entryStart entryFinish entryEvents)
    (splitTrace : entryEvents = before ++ copied.map Discv5.EntrySet.X86_64.Event.copy ++ after)
    (preRun : Discv5.Copy.X86_64.Retires (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) stop copyStart pre current)
    (run : Discv5.Copy.X86_64.Retires (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget initial.rip)) stop current remaining finish)
    (splitCopy : copied = pre ++ remaining) (clear : copyStart.flags.df = false)
    (childSP : copyStart.regs.rsp = initial.regs.rsp - 160#64)
    (finishCondition : StackCondition initial finish) :
    CheckedRun initial.rip (continuation initial) (StackCondition initial) current remaining.length finish := by
  induction run generalizing pre with
  | done => exact .done _ finishCondition
  | @next state final instr tail live away fetched rest ih =>
    have currentSP := completed_copy_segment_prefix_rsp entry done splitTrace preRun (by simpa [List.append_assoc] using splitCopy) clear
    have atSP : state.regs.rsp = initial.regs.rsp - 160#64 ∨
        state.regs.rsp = (initial.regs.rsp - 160#64) + 8#64 := by
      rcases currentSP with h | h
      · exact Or.inl (h.trans childSP)
      · exact Or.inr (by rw [h,childSP])
    have inChild := in_copy_of_fetch rootEntry fetched
    have noCaller : fetch initial.rip state = none := no_caller_fetch rootEntry (fun h => caller_copy_apart rootEntry _ h inChild)
    have noEntry : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) state = none := by
      cases h : Discv5.EntrySet.X86_64.fetch (entrySetTarget initial.rip) state with
      | none => rfl
      | some instr => exact (entry_codes_apart rootEntry _ (in_entry_of_fetch rootEntry h) inChild).elim
    have running : state.rip ≠ continuation initial := by
      intro eq
      exact rootEntry.returnOutside (copyCode initial) (by simp [codeRegions]) (eq ▸ inChild)
    have native : nativeFetch initial.rip state = some instr := by
      simp [nativeFetch,noCaller,Discv5.EntrySet.X86_64.nativeFetch,noEntry,fetched]
    have condition : StackCondition initial state := ⟨fun _ => deep_child_nat rootEntry.stackLower atSP,fun h => (running h).elim⟩
    have one : Discv5.Copy.X86_64.Retires _ stop state [Discv5.Copy.X86_64.observe state instr] (step instr state) :=
      .next live away fetched (.done _)
    have pre' := preRun.append one
    have split' : copied = (pre ++ [Discv5.Copy.X86_64.observe state instr]) ++ tail := by simpa [List.append_assoc] using splitCopy
    have rest' := ih pre' split' finishCondition
    simpa using CheckedRun.next condition running (.step instr live native) rest'

end Discv5.SetEndpoint.X86_64
