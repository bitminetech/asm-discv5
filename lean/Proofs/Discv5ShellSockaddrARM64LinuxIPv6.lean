import Proofs.Discv5ShellSockaddrARM64Linux

namespace Discv5.ShellSockaddr.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def v6Header (s : State) : Memory :=
  ((cleared s).mem.write16 (output s) 10).write16 (output s + 2#64) ((reversedPort s).truncate 16)

def v6Memory (s : State) : Memory :=
  if tag s = 6#64 then
    ((v6Header s).write64 (output s + 8#64) (s.mem.read64 (input s + 16#64))).write64
      (output s + 16#64) (s.mem.read64 (input s + 24#64))
  else
    ((v6Header s).write16 (output s + 18#64) 65535).write32 (output s + 20#64)
      (s.mem.read32 (input s + 16#64))

def v6Trace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6, plain s 16, plain s 17, plain s 18,
    writing s 19 0 2, writing s 20 2 2, plain s 21, plain s 22] ++
  if tag s = 6#64 then
    [reading s 23 16 16, writing s 24 8 16, plain s 25, plain s 26]
  else
    [plain s 27, plain s 28, plain s 29, writing s 30 18 2,
     reading s 31 16 4, writing s 32 20 4, plain s 33, plain s 34]

theorem ipv6 {s : State} (entry : Entry .linux s) (family6 : family s = 6#64) :
    ∃ final, Completed .linux s.pc (continuation s) s (v6Trace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = v6Memory s ∧
      final.readReg64 .x0 = 28#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .linux s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c16, l5⟩ := cmp_branch (site := 5) (taken := 16) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : ¬ (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 := by
    change family s ≠ 4#64
    rw [family6]
    decide
  simp only [if_neg a] at c16 l5
  obtain ⟨c18, l16⟩ := cmp_branch (site := 16) (taken := 35) entry c16
    .x1 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have b : (compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
    (sitePC s.pc 16)).readReg64 .x1 = (6 : BitVec 12).zeroExtend 64 := family6
  simp only [if_pos b] at c18 l16
  obtain ⟨c19, l18⟩ := cursor_mov entry c18 .W32 11 10 (by decide) (by decide +kernel)
  obtain ⟨c20, l19⟩ := cursor_str entry c19 .H16 (.gpr 11) 0 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c21, l20⟩ := cursor_str entry c20 .H16 (.gpr 10) 2 (by decide) rfl (by decide) (by decide +kernel)
  have firstPart := (prepare entry).append (l5.append (l16.append (l18.append (l19.append l20))))
  obtain ⟨c23, l21⟩ := cmp_branch (site := 21) (taken := 27) entry c21
    (.gpr 9) 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  by_cases six : tag s = 6#64
  · have guard : c21.state.readReg64 (.gpr 9) = (6 : BitVec 12).zeroExtend 64 := six
    simp only [if_pos guard] at c23 l21
    obtain ⟨c24, l23⟩ := cursor_ldr_pair entry c23 11 12 16 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c25, l24⟩ := cursor_str_pair entry c24 (.gpr 11) (.gpr 12) 8 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c26, l25⟩ := cursor_mov entry c25 .W64 0 28 (by decide) (by decide +kernel)
    have l26 := cursor_return entry c26 rfl (by decide) (by decide +kernel)
    have path := (firstPart.append (l21.append (l23.append (l24.append (l25.append l26))))).finish rfl
    have done : Completed .linux s.pc (continuation s) s (v6Trace s)
        (c26.state.setPC (continuation s)) := by
      rw [v6Trace, if_pos six]
      simpa only [List.append_assoc] using path
    refine ⟨_, done, c26.frame, ?_, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    · rw [v6Memory, if_pos six, v6Header]
      change ((((cleared s).mem.write16 (output s + 0#64) 10).write16 (output s + 2#64)
        ((reversedPort s).truncate 16)).write64 (output s + 8#64)
        (s.mem.read64 (input s + 16#64))).write64 (output s + 16#64)
        (s.mem.read64 (input s + 24#64)) = _
      rw [BitVec.add_zero]
    · intro r h0 h9 h10 h11 h12
      change r ≠ 0#5 at h0
      change r ≠ 9#5 at h9
      change r ≠ 10#5 at h10
      change r ≠ 11#5 at h11
      change r ≠ 12#5 at h12
      simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
        portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
        RegFile.read, h0, h9, h10, h11, h12]
  · have four : tag s = 4#64 := entry.typedTag.resolve_right six
    have guard : c21.state.readReg64 (.gpr 9) ≠ (6 : BitVec 12).zeroExtend 64 := six
    simp only [if_neg guard] at c23 l21
    obtain ⟨c29, l27⟩ := cmp_branch (site := 27) (taken := 35) entry c23
      (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have yes : c23.state.readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := four
    simp only [if_pos yes] at c29 l27
    obtain ⟨c30, l29⟩ := cursor_mov entry c29 .W32 11 65535 (by decide) (by decide +kernel)
    obtain ⟨c31, l30⟩ := cursor_str entry c30 .H16 (.gpr 11) 18 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c32, l31⟩ := cursor_ldr32 entry c31 11 16 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c33, l32⟩ := cursor_str entry c32 .W32 (.gpr 11) 20 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c34, l33⟩ := cursor_mov entry c33 .W64 0 28 (by decide) (by decide +kernel)
    have l34 := cursor_return entry c34 rfl (by decide) (by decide +kernel)
    have path := (firstPart.append (l21.append (l27.append
      (l29.append (l30.append (l31.append (l32.append (l33.append l34)))))))).finish rfl
    have done : Completed .linux s.pc (continuation s) s (v6Trace s)
        (c34.state.setPC (continuation s)) := by
      rw [v6Trace, if_neg six]
      simpa only [List.append_assoc] using path
    refine ⟨_, done, c34.frame, ?_, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    · rw [v6Memory, if_neg six, v6Header]
      change (((((cleared s).mem.write16 (output s + 0#64) 10).write16 (output s + 2#64)
        ((reversedPort s).truncate 16)).write16 (output s + 18#64) 65535).write32
        (output s + 20#64) (((s.mem.read32 (input s + 16#64)).zeroExtend 64).truncate 32)) = _
      have h (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by simp [BitVec.truncate, BitVec.zeroExtend]
      rw [BitVec.add_zero, h]
    · intro r h0 h9 h10 h11 _
      change r ≠ 0#5 at h0
      change r ≠ 9#5 at h9
      change r ≠ 10#5 at h10
      change r ≠ 11#5 at h11
      simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
        portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
        RegFile.read, h0, h9, h10, h11]

end Discv5.ShellSockaddr.ARM64.Linux
