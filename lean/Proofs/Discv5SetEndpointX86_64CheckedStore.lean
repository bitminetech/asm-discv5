import Proofs.Discv5SetEndpointX86_64CheckedCopy

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem store_retires_append {base : Val} {s t u : Cpu} {a b : List Discv5.StoreBE.X86_64.Observation}
    (first : Discv5.StoreBE.X86_64.Retires base a s t) (second : Discv5.StoreBE.X86_64.Retires base b t u) :
    Discv5.StoreBE.X86_64.Retires base (a ++ b) s u := by
  induction first with
  | stop => exact second
  | next live fetched rest ih => exact .next live fetched (ih second)

theorem checked_store_retires {g : Grants} {initial storeStart storeFinish current finish : Cpu}
    {events pre remaining : List Discv5.StoreBE.X86_64.Observation}
    (rootEntry : Entry g initial)
    (entry : Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) storeStart)
    (done : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) storeStart storeFinish events)
    (preRun : Discv5.StoreBE.X86_64.Retires (storeBETarget initial.rip) pre storeStart current)
    (run : Discv5.StoreBE.X86_64.Retires (storeBETarget initial.rip) remaining current finish)
    (splitTrace : events = pre ++ remaining)
    (childSP : storeStart.regs.rsp = initial.regs.rsp - 80#64)
    (finishCondition : StackCondition initial finish) :
    CheckedRun initial.rip (continuation initial) (StackCondition initial) current remaining.length finish := by
  induction run generalizing pre with
  | stop => exact .done _ finishCondition
  | @next state final instr tail live fetched rest ih =>
    have currentSP := store_completed_prefix_rsp entry done preRun (by simpa [List.append_assoc] using splitTrace)
    have atSP : state.regs.rsp = initial.regs.rsp - 80#64 ∨
        state.regs.rsp = (initial.regs.rsp - 80#64) + 8#64 := by
      rcases currentSP with h | h
      · exact Or.inl (h.trans childSP)
      · exact Or.inr (by rw [h,childSP])
    have inChild := in_store_of_fetch rootEntry fetched
    have noCaller : fetch initial.rip state = none := no_caller_fetch rootEntry (fun h => caller_store_apart rootEntry _ h inChild)
    have running : state.rip ≠ continuation initial := by
      intro eq
      exact rootEntry.returnOutside (storeCode initial) (by simp [codeRegions]) (eq ▸ inChild)
    have native : nativeFetch initial.rip state = some instr := by
      simp [nativeFetch,noCaller,no_entry_native_fetch rootEntry inChild,fetched]
    have condition : StackCondition initial state := ⟨fun _ => shallow_child_nat rootEntry.stackLower atSP,fun h => (running h).elim⟩
    have one : Discv5.StoreBE.X86_64.Retires _ [Discv5.StoreBE.X86_64.observe state instr] state (step instr state) :=
      .next live fetched (.stop _)
    have pre' := store_retires_append preRun one
    have split' : events = (pre ++ [Discv5.StoreBE.X86_64.observe state instr]) ++ tail := by simpa [List.append_assoc] using splitTrace
    have rest' := ih pre' split' finishCondition
    simpa using CheckedRun.next condition running (.step instr live native) rest'

end Discv5.SetEndpoint.X86_64
