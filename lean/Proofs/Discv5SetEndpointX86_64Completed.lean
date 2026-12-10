import Proofs.Discv5SetEndpointX86_64Deterministic

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem execution_raw {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t events, Completed g s t events ∧ events.length ≤ 13200 ∧ t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.X86_64.slotByte s t.mem slot off =
          (rawUpdate (Discv5.EntrySet.X86_64.oldEntries s)
            (Discv5.EntrySet.X86_64.slotByte s s.mem) (requestedEntries s)).bytes slot off := by
  by_cases four : family s = 4#64
  · obtain ⟨t,events,done,bound,sp,abi,status,raw⟩ := known_raw_execution entry false four
    exact ⟨t,events,done,bound,sp,abi,raw⟩
  · by_cases six : family s = 6#64
    · obtain ⟨t,events,done,bound,sp,abi,status,raw⟩ := known_raw_execution entry true six
      exact ⟨t,events,done,bound,sp,abi,raw⟩
    · obtain ⟨t,events,done,bound,status,sp,abi,frame⟩ := unknown_execution entry four six
      refine ⟨t,events,done,by omega,sp,abi,?_⟩
      intro slot fit off inside
      simpa [requestedEntries,four,six,rawUpdate] using frame.slotByte entry fit inside

theorem completed_raw {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed g s t events) :
    t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧
      ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
        Discv5.EntrySet.X86_64.slotByte s t.mem slot off =
          (rawUpdate (Discv5.EntrySet.X86_64.oldEntries s)
            (Discv5.EntrySet.X86_64.slotByte s s.mem) (requestedEntries s)).bytes slot off := by
  obtain ⟨other,trace,complete,bound,sp,abi,raw⟩ := execution_raw entry
  have same := (completed_unique entry done complete).1
  subst other
  exact ⟨sp,abi,raw⟩

end Discv5.SetEndpoint.X86_64
