import Proofs.Discv5ShellNowX86_64LinuxTrace

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option linter.unusedSimpArgs false

theorem quiet_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) :
    Granted g s (quiet s.rip i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fit
    have inside := slotByte entry i j fit
    exact ⟨inside, entry.codeGrant _ inside⟩
  · simp [quiet]
  · simp [quiet]

theorem read_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) (address : Val)
    (permitted : ∀ j < 8, readableRegion s.regs.rsp (address + BitVec.ofNat 64 j)) :
    Granted g s (readEvent s.rip address i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fit
    have inside := slotByte entry i j fit
    exact ⟨inside, entry.codeGrant _ inside⟩
  · intro a n access j fit
    simp only [readEvent, Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have inside := permitted j fit
    exact ⟨inside, entry.readGrant _ inside⟩
  · simp [readEvent]

theorem call_granted {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Granted g s (callEvent s.rip s.regs.rsp c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fit
    have inside := slotByte entry 4 j (by simpa [width, lengths] using fit)
    exact ⟨inside, entry.codeGrant _ inside⟩
  · simp [callEvent]
  · intro a member
    simp only [callEvent, List.mem_map] at member
    obtain ⟨i, _, rfl⟩ := member
    have inside := loanByte entry i.val i.isLt
    exact ⟨inside, entry.writeGrant _ inside⟩

theorem low_granted {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s (readEvent s.rip (timespec s.regs.rsp).base 9) := by
  apply read_granted entry
  intro j fit
  exact Or.inl (loanByte entry j (by omega))

theorem high_granted {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s (readEvent s.rip ((timespec s.regs.rsp).base + 8) 10) := by
  apply read_granted entry
  intro j fit
  exact Or.inl (loanHighByte entry j fit)

theorem return_granted {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s (readEvent s.rip s.regs.rsp 16) := by
  apply read_granted entry
  intro j fit
  exact Or.inr (region_offset _ entry.returnSlotValid j fit)

theorem route_granted {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (event : Observation) (member : event ∈ route c s.rip s.regs.rsp) : Granted g s event := by
  cases c <;> simp only [route, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] at member
  all_goals
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try contradiction
    all_goals
      try cases h
      first
      | exact quiet_granted entry _
      | exact call_granted entry _
      | exact low_granted entry
      | exact high_granted entry
      | exact return_granted entry

theorem memory_proof : requirements.memorySafety := by
  intro g c s t events entry complete
  have verified := run entry c
  obtain ⟨state, trace⟩ := complete.1.unique verified.1 complete.2 verified.2
  subst t
  rw [trace, trace_shape entry c]
  exact ⟨route_granted entry c, final_frame entry c⟩

end Discv5.ShellNow.X86_64.Linux
