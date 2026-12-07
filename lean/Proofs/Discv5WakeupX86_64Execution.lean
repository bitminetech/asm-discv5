import Proofs.Discv5WakeupX86_64Completed

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem complete_exists {g : Grants} {extent : Nat} {s : Cpu} (checked : CheckedAction)
    (entry : Entry g extent s) : ∃ t events, Nonempty (Run s t events) := by
  obtain ⟨a,b,u,trace,before,view,kindReg,_,nested,bound,result,deadline,payload,ready,memory,rax,system⟩ :=
    action_run checked entry (action_canonical entry)
  let t := returned s u
  let events : Transcript := ⟨preCallTrace s, trace, payloadTrace s.rip b ++ returnTrace s⟩
  have out : t.regs.rax = u.regs.rax := by
    change (restoredRegisters s.regs 6 (gapRemoved s u).regs).rax = u.regs.rax
    exact (restored_only_spills s.regs (gapRemoved s u).regs 6).2
  have live : t.ms = none := (pop_state_live s u 6).trans ready.live
  have saved (r : GPR) (member : r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15]) :
      t.regs.get r = s.regs.get r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst r <;>
      simp only [t, returned, popState, gapRemoved, update, restoredRegisters,
        Discv5.Bucket.X86_64.spillRegister, Regs.get, Regs.set]
  have finish : SystemPreserved u t := by
    unfold t returned popState gapRemoved update
    exact ⟨rfl,rfl,rfl,rfl⟩
  have endReplay : Replay s.rip (continuation s) b (payloadTrace s.rip b ++ returnTrace s) t :=
    payload.append (return_path entry.frame ready)
  have callPC : a.rip = actionPC s.rip := view.ip
  have ret : t.rip = continuation s := rfl
  have full : Completed s t events :=
    .returned (a:=a) (b:=b) (t:=t) before callPC view.resume nested endReplay ret
  have returnedMem : t.mem = u.mem := by
    simp only [t, returned, update, popState, gapRemoved]
  have sameMem := returnedMem.trans memory
  let run : Run s t events :=
    { callState := a
      actionResult := b
      atCall := view
      kindReg := kindReg
      action := nested
      result := result
      deadline := deadline
      completed := full
      returnPC := ret
      returnSP := by change s.regs.rsp + 8#64 = s.regs.rsp + 8#64; rfl
      running := live
      nonvolatile := saved
      outputReg := out.trans rax
      memory := sameMem
      system := system.trans finish
      first := rfl
      last := rfl
      nestedBound := bound }
  exact ⟨t, events, ⟨run⟩⟩

end Discv5.Wakeup.X86_64
