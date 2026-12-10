import Proofs.Discv5SessionPutX86_64Scan

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

theorem find_call_entry {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (12 : Site)) (away : s.rip ≠ stop)
    (targetCanonical : canonical (findTarget base) = true) :
    let op : Instr := ⟨.call (.rel (-162)), 5⟩
    let final := step op s
    Replay base stop s [⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩] final ∧
      final.rip = findTarget base ∧ final.regs.rsp = s.regs.rsp - 8#64 ∧
      final.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) ∧ final.ms = none := by
  dsimp only
  have code : instructionAt (12 : Site) = ⟨.call (.rel (-162)), 5⟩ := by decide +kernel
  have fetched := fetch_site base s (12 : Site) loaded here
  rw [code] at fetched
  have target : s.rip + 5#64 + (-162#64) = findTarget base := by
    rw [here]
    simpa only [sitePC, offsets] using find_call_target base
  have can : canonical (s.rip + 5#64 + (-162#64)) = true := by rw [target]; exact targetCanonical
  have effect := step_call_rel (-162#64) live (len := 5) can
  have seen : observe s ⟨.call (.rel (-162)), 5⟩ = ⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ := rfl
  constructor
  · rw [← seen]
    exact .next live away fetched (.done _)
  · change (step ⟨.call (.rel (-162#64)), 5⟩ s).rip = _ ∧
      (step ⟨.call (.rel (-162#64)), 5⟩ s).regs.rsp = _ ∧
      (step ⟨.call (.rel (-162#64)), 5⟩ s).mem = _ ∧
      (step ⟨.call (.rel (-162#64)), 5⟩ s).ms = _
    rw [effect]
    simp only [Regs.get, Regs.set, live, and_true]
    exact ⟨target, rfl, rfl⟩

theorem first_copy_call_entry {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (32 : Site)) (away : s.rip ≠ stop)
    (targetCanonical : canonical (copyTarget base) = true) :
    let op : Instr := ⟨.call (.rel (-7066)), 5⟩
    let final := step op s
    Replay base stop s [⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩] final ∧
      final.rip = copyTarget base ∧ final.regs.rsp = s.regs.rsp - 8#64 ∧
      final.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) ∧ final.ms = none := by
  dsimp only
  have code : instructionAt (32 : Site) = ⟨.call (.rel (-7066)), 5⟩ := by decide +kernel
  have fetched := fetch_site base s (32 : Site) loaded here
  rw [code] at fetched
  have target : s.rip + 5#64 + (-7066#64) = copyTarget base := by
    rw [here]
    simpa only [sitePC, offsets] using first_copy_call_target base
  have can : canonical (s.rip + 5#64 + (-7066#64)) = true := by rw [target]; exact targetCanonical
  have effect := step_call_rel (-7066#64) live (len := 5) can
  have seen : observe s ⟨.call (.rel (-7066)), 5⟩ = ⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ := rfl
  constructor
  · rw [← seen]
    exact .next live away fetched (.done _)
  · change (step ⟨.call (.rel (-7066#64)), 5⟩ s).rip = _ ∧
      (step ⟨.call (.rel (-7066#64)), 5⟩ s).regs.rsp = _ ∧
      (step ⟨.call (.rel (-7066#64)), 5⟩ s).mem = _ ∧
      (step ⟨.call (.rel (-7066#64)), 5⟩ s).ms = _
    rw [effect]
    simp only [Regs.get, Regs.set, live, and_true]
    exact ⟨target, rfl, rfl⟩

theorem second_copy_call_entry {base stop : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (36 : Site)) (away : s.rip ≠ stop)
    (targetCanonical : canonical (copyTarget base) = true) :
    let op : Instr := ⟨.call (.rel (-7083)), 5⟩
    let final := step op s
    Replay base stop s [⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩] final ∧
      final.rip = copyTarget base ∧ final.regs.rsp = s.regs.rsp - 8#64 ∧
      final.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) ∧ final.ms = none := by
  dsimp only
  have code : instructionAt (36 : Site) = ⟨.call (.rel (-7083)), 5⟩ := by decide +kernel
  have fetched := fetch_site base s (36 : Site) loaded here
  rw [code] at fetched
  have target : s.rip + 5#64 + (-7083#64) = copyTarget base := by
    rw [here]
    simpa only [sitePC, offsets] using second_copy_call_target base
  have can : canonical (s.rip + 5#64 + (-7083#64)) = true := by rw [target]; exact targetCanonical
  have effect := step_call_rel (-7083#64) live (len := 5) can
  have seen : observe s ⟨.call (.rel (-7083)), 5⟩ = ⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ := rfl
  constructor
  · rw [← seen]
    exact .next live away fetched (.done _)
  · change (step ⟨.call (.rel (-7083#64)), 5⟩ s).rip = _ ∧
      (step ⟨.call (.rel (-7083#64)), 5⟩ s).regs.rsp = _ ∧
      (step ⟨.call (.rel (-7083#64)), 5⟩ s).mem = _ ∧
      (step ⟨.call (.rel (-7083#64)), 5⟩ s).ms = _
    rw [effect]
    simp only [Regs.get, Regs.set, live, and_true]
    exact ⟨target, rfl, rfl⟩

end Discv5.SessionPut.X86_64
