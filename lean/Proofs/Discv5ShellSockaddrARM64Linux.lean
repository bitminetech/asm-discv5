import Proofs.Discv5ShellSockaddrARM64Transfer

namespace Discv5.ShellSockaddr.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

def v4Trace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6, plain s 7, plain s 8, plain s 9,
    writing s 10 0 2, writing s 11 2 2, reading s 12 16 4, writing s 13 4 4, plain s 14, plain s 15]

def v4Memory (s : State) : Memory :=
  let header := (cleared s).mem.write16 (output s) 2
  let port := header.write16 (output s + 2#64) ((reversedPort s).truncate 16)
  port.write32 (output s + 4#64) (s.mem.read32 (input s + 16#64))

theorem ipv4 {s : State} (entry : Entry .linux s) (family4 : family s = 4#64) (tag4 : tag s = 4#64) :
    ∃ final, Completed .linux s.pc (continuation s) s (v4Trace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = v4Memory s ∧
      final.readReg64 .x0 = 16#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .linux s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c7, l5⟩ := cmp_branch (site := 5) (taken := 16) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 := family4
  simp only [if_pos a] at c7 l5
  obtain ⟨c9, l7⟩ := cmp_branch (site := 7) (taken := 35) entry c7
    (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have b : (compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 7)).readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := tag4
  simp only [if_pos b] at c9 l7
  obtain ⟨c10, l9⟩ := cursor_mov entry c9 .W32 11 2 (by decide) (by decide +kernel)
  obtain ⟨c11, l10⟩ := cursor_str entry c10 .H16 (.gpr 11) 0 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c12, l11⟩ := cursor_str entry c11 .H16 (.gpr 10) 2 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c13, l12⟩ := cursor_ldr32 entry c12 11 16 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c14, l13⟩ := cursor_str entry c13 .W32 (.gpr 11) 4 (by decide) rfl (by decide) (by decide +kernel)
  obtain ⟨c15, l14⟩ := cursor_mov entry c14 .W64 0 16 (by decide) (by decide +kernel)
  have l15 := cursor_return entry c15 rfl (by decide) (by decide +kernel)
  have path := (prepare entry).append (l5.append (l7.append
    (l9.append (l10.append (l11.append (l12.append (l13.append (l14.append l15))))))))
  refine ⟨_, path.finish rfl, c15.frame, ?_, rfl, ?_, rfl⟩
  · change (((cleared s).mem.write16 (output s + 0#64) 2).write16 (output s + 2#64)
      ((reversedPort s).truncate 16)).write32 (output s + 4#64)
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

def rejectedTrace (s : State) : List Observation :=
  prepareTrace s ++ [plain s 5, plain s 6] ++
  (if family s = 4#64 then [plain s 7, plain s 8] else [plain s 16, plain s 17]) ++
  [plain s 35, plain s 36]

theorem rejected {s : State} (entry : Entry .linux s) (not6 : family s ≠ 6#64)
    (wrong : family s = 4#64 → tag s ≠ 4#64) :
    ∃ final, Completed .linux s.pc (continuation s) s (rejectedTrace s) final ∧
      Frame (output s) s.mem final.mem ∧ final.mem = (cleared s).mem ∧
      final.readReg64 .x0 = 0#64 ∧ Preserved s final ∧ EnvironmentalFrame s final := by
  have c5 : Cursor .linux s 5 (cleared s) := ⟨rfl, entry.running, cleared_frame s⟩
  obtain ⟨c7, l5⟩ := cmp_branch (site := 5) (taken := 16) entry c5
    .x1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a : (cleared s).readReg64 .x1 = (4 : BitVec 12).zeroExtend 64 ↔ family s = 4#64 := Iff.rfl
  by_cases four : family s = 4#64
  · simp only [if_pos (a.mpr four)] at c7 l5
    obtain ⟨c35, l7⟩ := cmp_branch (site := 7) (taken := 35) entry c7
      (.gpr 9) 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b : ¬(compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 7)).readReg64 (.gpr 9) = (4 : BitVec 12).zeroExtend 64 := wrong four
    simp only [if_neg b] at c35 l7
    obtain ⟨c36, l35⟩ := cursor_mov entry c35 .W64 0 0 (by decide) (by decide +kernel)
    have l36 := cursor_return entry c36 rfl (by decide) (by decide +kernel)
    have path := ((prepare entry).append (l5.append (l7.append (l35.append l36)))).finish rfl
    have eq : rejectedTrace s = prepareTrace s ++ ([plain s 5, plain s 6] ++
        ([plain s 7, plain s 8] ++ ([plain s 35] ++ [plain s 36]))) := by
      rw [rejectedTrace, if_pos four]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨c36.state.setPC (continuation s), eq.symm ▸ path, c36.frame, rfl, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    intro r h0 h9 h10 _ _
    change r ≠ 0#5 at h0
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
      portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
      RegFile.read, h0, h9, h10]
  · simp only [if_neg (fun h => four (a.mp h))] at c7 l5
    obtain ⟨c35, l16⟩ := cmp_branch (site := 16) (taken := 35) entry c7
      .x1 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b : ¬(compare (cleared s) ((cleared s).readReg64 .x1) ((4 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 16)).readReg64 .x1 = (6 : BitVec 12).zeroExtend 64 := not6
    simp only [if_neg b] at c35 l16
    obtain ⟨c36, l35⟩ := cursor_mov entry c35 .W64 0 0 (by decide) (by decide +kernel)
    have l36 := cursor_return entry c36 rfl (by decide) (by decide +kernel)
    have path := ((prepare entry).append (l5.append (l16.append (l35.append l36)))).finish rfl
    have eq : rejectedTrace s = prepareTrace s ++ ([plain s 5, plain s 6] ++
        ([plain s 16, plain s 17] ++ ([plain s 35] ++ [plain s 36]))) := by
      rw [rejectedTrace, if_neg four]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨c36.state.setPC (continuation s), eq.symm ▸ path, c36.frame, rfl, rfl, ⟨entry.running, rfl, rfl, ?_⟩, rfl⟩
    intro r h0 h9 h10 _ _
    change r ≠ 0#5 at h0
    change r ≠ 9#5 at h9
    change r ≠ 10#5 at h10
    simp [State.setPC, writeAt, memoryAt, compare, cleared, clearedPart, portReversed,
      portLoaded, tagLoaded, State.setPState, State.setMem, State.writeReg64, RegFile.write,
      RegFile.read, h0, h9, h10]

end Discv5.ShellSockaddr.ARM64.Linux
