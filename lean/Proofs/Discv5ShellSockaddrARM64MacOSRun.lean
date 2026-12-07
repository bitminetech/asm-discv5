import Proofs.Discv5ShellSockaddrARM64Transfer

namespace Discv5.ShellSockaddr.ARM64.MacOS

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def v4Trace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6, plain s 7, plain s 8, plain s 9,
    writing s 10 0 1, plain s 11, writing s 12 1 1, writing s 13 2 2,
    reading s 14 16 4, writing s 15 4 4, plain s 16, plain s 17]

def v4Memory (s : State) : Memory :=
  let header := ((cleared s).mem.write8 (output s) 16).write8 (output s + 1#64) 2
  let port := header.write16 (output s + 2#64) ((reversedPort s).truncate 16)
  port.write32 (output s + 4#64) (s.mem.read32 (input s + 16#64))

def rejectedTrace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6] ++
  (if family s = 4#64 then [plain s 7, plain s 8] else [plain s 18, plain s 19]) ++
  [plain s 39, plain s 40]

def v6Trace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6, plain s 18, plain s 19, plain s 20,
    writing s 21 0 1, plain s 22, writing s 23 1 1, writing s 24 2 2, plain s 25, plain s 26] ++
  if tag s = 6#64 then
    [reading s 27 16 16, writing s 28 8 16, plain s 29, plain s 30]
  else
    [plain s 31, plain s 32, plain s 33, writing s 34 18 2,
     reading s 35 16 4, writing s 36 20 4, plain s 37, plain s 38]

theorem ipv4 {s : State} (entry : Entry .macos s) (family4 : family s = 4#64) (tag4 : tag s = 4#64) :
    ∃ final, Completed .macos s.pc (continuation s) s (v4Trace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = v4Memory s ∧
      final.readReg64 .x0 = 16#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .macos s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c7, l5⟩ := cmp_branch (site := 5) (taken := 18) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 := family4
  simp only [if_pos a] at c7 l5
  obtain ⟨c9, l7⟩ := cmp_branch (site := 7) (taken := 39) entry c7
    (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have b : (compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 7)).readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := tag4
  simp only [if_pos b] at c9 l7
  obtain ⟨c10, l9⟩ := cursor_mov entry c9 .W32 11 16 (by decide) (by decide +kernel)
  obtain ⟨c11, l10⟩ := cursor_str entry c10 .B8 (.gpr 11) 0 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c12, l11⟩ := cursor_mov entry c11 .W32 11 2 (by decide) (by decide +kernel)
  obtain ⟨c13, l12⟩ := cursor_str entry c12 .B8 (.gpr 11) 1 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c14, l13⟩ := cursor_str entry c13 .H16 (.gpr 10) 2 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c15, l14⟩ := cursor_ldr32 entry c14 11 16 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c16, l15⟩ := cursor_str entry c15 .W32 (.gpr 11) 4 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c17, l16⟩ := cursor_mov entry c16 .W64 0 16 (by decide) (by decide +kernel)
  have l17 := cursor_return entry c17 rfl (by decide) (by decide +kernel)
  have path := (prepare entry).append (l5.append (l7.append
    (l9.append (l10.append (l11.append (l12.append (l13.append (l14.append (l15.append (l16.append l17))))))))))
  refine ⟨_, path.finish rfl, c17.frame, ?_, rfl, ?_, rfl⟩
  · change ((((cleared s).mem.write8 (output s + 0#64) 16).write8 (output s + 1#64) 2).write16 (output s + 2#64) ((reversedPort s).truncate 16)).write32 (output s + 4#64)
      (((s.mem.read32 (input s + 16#64)).zeroExtend 64).truncate 32) = v4Memory s
    rw [BitVec.add_zero]
    have h (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by simp [BitVec.truncate, BitVec.zeroExtend]
    rw [h]
    rfl
  · refine ⟨entry.running, rfl, rfl, ?_⟩
    intro r h0 h9 h10 h11 _
    change r ≠ 0#5 at h0
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    change r ≠ 11#5 at h11
    simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
      portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
      RegFile.read, h0, h9, h10, h11]

theorem rejected {s : State} (entry : Entry .macos s) (not6 : family s ≠ 6#64)
    (wrong : family s = 4#64 → tag s ≠ 4#64) :
    ∃ final, Completed .macos s.pc (continuation s) s (rejectedTrace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = (cleared s).mem ∧
      final.readReg64 .x0 = 0#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .macos s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c7, l5⟩ := cmp_branch (site := 5) (taken := 18) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 ↔ family s = 4#64 := Iff.rfl
  by_cases four : family s = 4#64
  · simp only [if_pos (a.mpr four)] at c7 l5
    obtain ⟨c39, l7⟩ := cmp_branch (site := 7) (taken := 39) entry c7
      (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b : ¬(compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 7)).readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := wrong four
    simp only [if_neg b] at c39 l7
    obtain ⟨c40, l39⟩ := cursor_mov entry c39 .W64 0 0 (by decide) (by decide +kernel)
    have l40 := cursor_return entry c40 rfl (by decide) (by decide +kernel)
    have path := ((prepare entry).append (l5.append (l7.append (l39.append l40)))).finish rfl
    have eq : rejectedTrace s = prepareTrace s ++ ([plain s 5, plain s 6] ++
        ([plain s 7, plain s 8] ++ ([plain s 39] ++ [plain s 40]))) := by
      rw [rejectedTrace, if_pos four]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨c40.state.setPC (continuation s), eq.symm ▸ path, c40.frame, rfl, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    intro r h0 h9 h10 _ _
    change r ≠ 0#5 at h0
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
      portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
      RegFile.read, h0, h9, h10]
  · simp only [if_neg (fun h => four (a.mp h))] at c7 l5
    obtain ⟨c39, l18⟩ := cmp_branch (site := 18) (taken := 39) entry c7
      .x1 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b : ¬(compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 18)).readReg64 .x1 = (6 : BitVec 12).zeroExtend 64 := not6
    simp only [if_neg b] at c39 l18
    obtain ⟨c40, l39⟩ := cursor_mov entry c39 .W64 0 0 (by decide) (by decide +kernel)
    have l40 := cursor_return entry c40 rfl (by decide) (by decide +kernel)
    have path := ((prepare entry).append (l5.append (l18.append (l39.append l40)))).finish rfl
    have eq : rejectedTrace s = prepareTrace s ++ ([plain s 5, plain s 6] ++
        ([plain s 18, plain s 19] ++ ([plain s 39] ++ [plain s 40]))) := by
      rw [rejectedTrace, if_neg four]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨c40.state.setPC (continuation s), eq.symm ▸ path, c40.frame, rfl, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    intro r h0 h9 h10 _ _
    change r ≠ 0#5 at h0
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
      portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
      RegFile.read, h0, h9, h10]

def v6Header (s : State) : Memory :=
  (((cleared s).mem.write8 (output s) 28).write8 (output s + 1#64) 30).write16
    (output s + 2#64) ((reversedPort s).truncate 16)

def v6Memory (s : State) : Memory :=
  if tag s = 6#64 then
    ((v6Header s).write64 (output s + 8#64) (s.mem.read64 (input s + 16#64))).write64
      (output s + 16#64) (s.mem.read64 (input s + 24#64))
  else
    ((v6Header s).write16 (output s + 18#64) 65535).write32 (output s + 20#64)
      (s.mem.read32 (input s + 16#64))

theorem ipv6 {s : State} (entry : Entry .macos s) (family6 : family s = 6#64) :
    ∃ final, Completed .macos s.pc (continuation s) s (v6Trace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = v6Memory s ∧
      final.readReg64 .x0 = 28#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .macos s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c18, l5⟩ := cmp_branch (site := 5) (taken := 18) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : ¬ (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 := by
    change family s ≠ 4#64
    rw [family6]
    decide
  simp only [if_neg a] at c18 l5
  obtain ⟨c20, l18⟩ := cmp_branch (site := 18) (taken := 39) entry c18
    .x1 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have b : (compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
    (sitePC s.pc 18)).readReg64 .x1 = (6 : BitVec 12).zeroExtend 64 := family6
  simp only [if_pos b] at c20 l18
  obtain ⟨c21, l20⟩ := cursor_mov entry c20 .W32 11 28 (by decide) (by decide +kernel)
  obtain ⟨c22, l21⟩ := cursor_str entry c21 .B8 (.gpr 11) 0 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c23, l22⟩ := cursor_mov entry c22 .W32 11 30 (by decide) (by decide +kernel)
  obtain ⟨c24, l23⟩ := cursor_str entry c23 .B8 (.gpr 11) 1 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c25, l24⟩ := cursor_str entry c24 .H16 (.gpr 10) 2 (by decide) rfl (by decide) (by decide +kernel)
  have firstPart := (prepare entry).append
    (l5.append (l18.append (l20.append (l21.append (l22.append (l23.append l24))))))
  obtain ⟨c27, l25⟩ := cmp_branch (site := 25) (taken := 31) entry c25
    (.gpr 9) 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  by_cases six : tag s = 6#64
  · have guard : c25.state.readReg64 (.gpr 9) = (6 : BitVec 12).zeroExtend 64 := six
    simp only [if_pos guard] at c27 l25
    obtain ⟨c28, l27⟩ := cursor_ldr_pair entry c27 11 12 16 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c29, l28⟩ := cursor_str_pair entry c28 (.gpr 11) (.gpr 12) 8 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c30, l29⟩ := cursor_mov entry c29 .W64 0 28 (by decide) (by decide +kernel)
    have l30 := cursor_return entry c30 rfl (by decide) (by decide +kernel)
    have path := (firstPart.append (l25.append (l27.append (l28.append (l29.append l30))))).finish rfl
    have done : Completed .macos s.pc (continuation s) s (v6Trace s)
        (c30.state.setPC (continuation s)) := by
      rw [v6Trace, if_pos six]
      simpa only [List.append_assoc] using path
    refine ⟨_, done, c30.frame, ?_, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    · rw [v6Memory, if_pos six, v6Header]
      change (((((cleared s).mem.write8 (output s + 0#64) 28).write8 (output s + 1#64) 30).write16 (output s + 2#64)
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
    have guard : c25.state.readReg64 (.gpr 9) ≠ (6 : BitVec 12).zeroExtend 64 := six
    simp only [if_neg guard] at c27 l25
    obtain ⟨c33, l31⟩ := cmp_branch (site := 31) (taken := 39) entry c27
      (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have yes : c27.state.readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := four
    simp only [if_pos yes] at c33 l31
    obtain ⟨c34, l33⟩ := cursor_mov entry c33 .W32 11 65535 (by decide) (by decide +kernel)
    obtain ⟨c35, l34⟩ := cursor_str entry c34 .H16 (.gpr 11) 18 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c36, l35⟩ := cursor_ldr32 entry c35 11 16 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c37, l36⟩ := cursor_str entry c36 .W32 (.gpr 11) 20 (by decide) rfl (by decide) (by decide +kernel)
    obtain ⟨c38, l37⟩ := cursor_mov entry c37 .W64 0 28 (by decide) (by decide +kernel)
    have l38 := cursor_return entry c38 rfl (by decide) (by decide +kernel)
    have path := (firstPart.append (l25.append (l31.append
      (l33.append (l34.append (l35.append (l36.append (l37.append l38)))))))).finish rfl
    have done : Completed .macos s.pc (continuation s) s (v6Trace s)
        (c38.state.setPC (continuation s)) := by
      rw [v6Trace, if_neg six]
      simpa only [List.append_assoc] using path
    refine ⟨_, done, c38.frame, ?_, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    · rw [v6Memory, if_neg six, v6Header]
      change ((((((cleared s).mem.write8 (output s + 0#64) 28).write8 (output s + 1#64) 30).write16 (output s + 2#64)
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

end Discv5.ShellSockaddr.ARM64.MacOS
