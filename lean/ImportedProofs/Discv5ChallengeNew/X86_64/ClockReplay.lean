import ImportedProofs.Discv5ChallengeNew.X86_64.Plain

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

def timestampBytes (s : Cpu) : Region := part (writtenSlot s) 64 8

private theorem retireClockRead {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 66) (scratchReg : v.regs.r15 = scratch s) :
    wrapperFrames s sha v (step (loadWord .rax .r15 24) v)
      [atOffset s.rip 66 (loadWord .rax .r15 24) [⟨false, clockAddress s, 8⟩]] ∧
      WrapperPlacement (s := s) sha (step (loadWord .rax .r15 24) v) 70 := by
  have effect := step_loadWord v phase.live .rax .r15 24
  unfold atOffset
  rw [← phase.pc]
  apply wrapper_linear entry phase (by decide) (by decide) (by decide) (by decide +kernel)
    ⟨.mov .q (.reg .rax) (.mem { base := some .r15, disp := 24 }), rfl⟩
  · simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
      loadWord, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get, scratchReg, clockAddress, Size.bytes]
  · intro p read
    exact single_read_grant (r := clockBytes s) entry (by simp [dataRegions]) read
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark
  · rw [effect]; rfl
  · rw [effect]; exact phase.live
  · rw [effect]

private theorem retireClockWrite {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 73) (challengeReg : v.regs.rbx = challenge s) :
    wrapperFrames s sha v (step saveClock v)
      [atOffset s.rip 73 saveClock [⟨true, (timestampBytes s).base, 8⟩]] ∧
      WrapperPlacement (s := s) sha (step saveClock v) 77 := by
  have effect := step_saveClock v phase.live
  have valid : (timestampBytes s).Valid :=
    part_valid (written_slot_valid entry) (by decide : 64 < 135) (by decide : 64 + 8 ≤ 135)
  unfold atOffset
  rw [← phase.pc]
  apply wrapper_linear entry phase (by decide) (by decide) (by decide) (by decide +kernel)
    ⟨.mov .q (.mem { base := some .rbx, disp := 64 }) (.reg .rax), rfl⟩
  · simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
      saveClock, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get, challengeReg,
      timestampBytes, part, writtenSlot, Size.bytes]
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark
  · intro p write
    exact single_write_grant (r := timestampBytes s) valid
      (fun _ place => slot_part_written entry (by decide : 0 < 8) (by decide : 64 + 8 ≤ 135) place) write
  · rw [effect]; rfl
  · rw [effect]; exact phase.live
  · rw [effect]

def drawSetup : List Plain := [.move .rdi .r12, .pointer .rsi .rbx 72 4, .literal .rdx 16]

def clockEvents (s : Cpu) : List Event :=
  [atOffset s.rip 66 (loadWord .rax .r15 24) [⟨false, clockAddress s, 8⟩]] ++
  Plain.events s.rip 70 [.increment] ++ [atOffset s.rip 73 saveClock [⟨true, (timestampBytes s).base, 8⟩]] ++
  Plain.events s.rip 77 drawSetup

theorem clock_replay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 66) (scratchReg : v.regs.r15 = scratch s)
    (challengeReg : v.regs.rbx = challenge s) :
    let out := executeLinear prepareDraw v
    wrapperFrames s sha v out (clockEvents s) ∧
      WrapperPlacement (s := s) sha out 89 ∧
      out.mem.readSize .q (sentAddress s) = (input s).clock + 1#64 := by
  obtain ⟨read, atInc⟩ := retireClockRead entry phase scratchReg
  obtain ⟨inc, atStore⟩ := Plain.precise_block entry [.increment] atInc (by decide +kernel)
  have stayed : (step increment (step (loadWord .rax .r15 24) v)).regs.rbx = challenge s := by
    rw [step_increment _ atInc.live, step_loadWord _ phase.live]
    exact challengeReg
  obtain ⟨write, after⟩ := retireClockWrite entry atStore stayed
  obtain ⟨setup, final⟩ := Plain.precise_block entry drawSetup after (by decide +kernel)
  refine ⟨((read.append inc).append write).append setup, final, ?_⟩
  have mem := (draw_arguments v phase.live).2.2.2.2.2.2.2.2.1
  rw [mem]
  change (v.mem.writeSize .q (v.regs.rbx + 64#64)
      (v.mem.readSize .q (v.regs.r15 + 24#64) + 1#64)).readSize .q (sentAddress s) = _
  rw [challengeReg, scratchReg]
  change (v.mem.writeSize .q (sentAddress s) (v.mem.readSize .q (clockAddress s) + 1#64)).readSize .q
    (sentAddress s) = _
  rw [read64_write64, phase.frame.clockWord entry]
  rfl

end Discv5.ChallengeNew.X86_64
