import Proofs.Discv5ShellEndpointARM64Transfer
import Std.Tactic.BVDecide

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

def port (s : State) : Address :=
  ((s.mem.read8 (input s + 2#64)) ++ (s.mem.read8 (input s + 3#64))).zeroExtend 64

def clearedPart (s : State) : State :=
  memoryAt s ((s.mem.write64 (output s + 0#64) 0).write64 (output s + 8#64) 0) (sitePC s.pc 1)

def cleared (s : State) : State :=
  memoryAt (clearedPart s) (((clearedPart s).mem.write64 (output s + 16#64) 0).write64 (output s + 24#64) 0)
    (sitePC s.pc 2)

def portLoaded (s : State) : State :=
  writeAt (cleared s) 10 ((s.mem.read16 (input s + 2#64)).zeroExtend 64) (sitePC s.pc 3)

def portReversed (s : State) : State := writeAt (portLoaded s) 10 (port s) (sitePC s.pc 4)

def portStored (s : State) : State :=
  memoryAt (portReversed s) ((cleared s).mem.write64 (output s + 0#64) (port s)) (sitePC s.pc 5)

def prepared (profile : Profile) (s : State) : State :=
  writeAt (portStored s) 9 ((family profile s).zeroExtend 64) (sitePC s.pc 6)

def prepareTrace (profile : Profile) (s : State) : List Observation :=
  [writing s 0 0 16, writing s 1 16 16, reading s 2 2 2, plain s 3, writing s 4 0 8,
    if profile = .macos then reading s 5 1 1 else reading s 5 0 2]

private theorem swap16 (lo hi : BitVec 8) :
    ((rev16_64 (BitVec.zeroExtend 64 (((hi ++ lo).zeroExtend 64).truncate 32))).truncate 32).zeroExtend 64 =
      (lo ++ hi).zeroExtend 64 := by
  unfold rev16_64
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_append, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases hi8 : i < 8
  · have a : i < 32 := by omega
    have b : 8 + i < 64 := by omega
    have c : 8 + i < 32 := by omega
    have d : ¬8 + i < 8 := by omega
    simp [hi8, a, b, c, d, bound]
  · by_cases hi16 : i < 16
    · have a : i < 32 := by omega
      have b : i - 8 < 64 := by omega
      have c : i - 8 < 32 := by omega
      have d : i - 8 < 8 := by omega
      simp [hi8, a, b, c, d, bound]
    · have no : ¬i - 8 < 8 := by omega
      by_cases hi32 : i < 32 <;> simp (discharger := omega) [hi8, hi32, no, bound]

private theorem eval_rev (profile : Profile) (s : State) :
    (program profile s.pc).evalInst (.dataProc1 .W32 .REV16 (.gpr 10) (.gpr 10)) (portLoaded s) =
      portReversed s := by
  have big : s.mem.read16 (input s + 2#64) =
      s.mem.read8 (input s + 3#64) ++ s.mem.read8 (input s + 2#64) := by
    unfold Memory.read16
    simp [BitVec.add_assoc]
  simp only [Program.evalInst, execInstWithSvc, execDataProc1, State.readReg, State.readReg32, State.writeReg]
  change writeAt (portLoaded s) 10
    (((rev16_64 (BitVec.zeroExtend 64 (((s.mem.read16 (input s + 2#64)).zeroExtend 64).truncate 32))).truncate 32
      |>.zeroExtend 64 |>.truncate 32).zeroExtend 64)
    (sitePC s.pc 3 + 4#64) = portReversed s
  rw [site_advance, big, swap16, widen_w32 _ (by decide : 8+8 ≤ 32)]
  rfl

theorem prepare {profile : Profile} {s : State} (entry : Entry profile s) :
    Segment profile s.pc (continuation s) s (prepareTrace profile s) (prepared profile s) ∧
      Cursor profile s 6 (prepared profile s) := by
  have c0 : Cursor profile s 0 s :=
    ⟨(BitVec.add_zero _).symm, entry.running, Discv5.ENREndpoint.ARM64.Frame.refl _ _⟩
  obtain ⟨c1, clear1⟩ := cursor_str_pair entry c0 .xzr .xzr 0 (by decide) rfl (by decide) rfl
  change Cursor profile s 1 (clearedPart s) at c1
  obtain ⟨c2, clear2⟩ := cursor_str_pair entry c1 .xzr .xzr 16 (by decide) rfl (by decide) rfl
  change Cursor profile s 2 (cleared s) at c2
  obtain ⟨c3, load⟩ := cursor_ldr16 entry c2 10 2 (by decide) rfl (by decide) rfl
  change Cursor profile s 3 (portLoaded s) at c3
  have step : (program profile s.pc).evalInst (instructions profile)[3]! (portLoaded s) = portReversed s :=
    eval_rev profile s
  have reverse := retire entry ⟨3, by decide⟩ c3.atSite c3.live c3.frame step
  change Segment profile s.pc (continuation s) (portLoaded s) [plain s 3] (portReversed s) at reverse
  have c4 : Cursor profile s 4 (portReversed s) := ⟨rfl, c3.live, c3.frame⟩
  obtain ⟨c5, store⟩ := cursor_str entry c4 .X64 (.gpr 10) 0 (by decide) rfl (by decide) rfl
  change Cursor profile s 5 (portStored s) at c5
  have before := clear1.append (clear2.append (load.append (reverse.append store)))
  cases profile with
  | linux =>
    obtain ⟨c6, tag⟩ := cursor_ldr16 entry c5 9 0 (by decide) rfl (by decide) (by decide +kernel)
    have outcome : c6.state = prepared .linux s := by
      change writeAt (portStored s) 9 ((s.mem.read16 (input s + 0#64)).zeroExtend 64) (sitePC s.pc 6) =
        writeAt (portStored s) 9 ((s.mem.read16 (input s)).zeroExtend 64) (sitePC s.pc 6)
      rw [BitVec.add_zero]
    exact ⟨outcome ▸ before.append tag, outcome ▸ c6⟩
  | windows =>
    obtain ⟨c6, tag⟩ := cursor_ldr16 entry c5 9 0 (by decide) rfl (by decide) (by decide +kernel)
    have outcome : c6.state = prepared .windows s := by
      change writeAt (portStored s) 9 ((s.mem.read16 (input s + 0#64)).zeroExtend 64) (sitePC s.pc 6) =
        writeAt (portStored s) 9 ((s.mem.read16 (input s)).zeroExtend 64) (sitePC s.pc 6)
      rw [BitVec.add_zero]
    exact ⟨outcome ▸ before.append tag, outcome ▸ c6⟩
  | macos =>
    obtain ⟨c6, tag⟩ := cursor_ldr8 entry c5 9 1 (by decide) rfl (by decide) (by decide +kernel)
    have outcome : c6.state = prepared .macos s := by
      change writeAt (portStored s) 9 ((s.mem.read8 (input s + 1#64)).zeroExtend 64) (sitePC s.pc 6) =
        writeAt (portStored s) 9 (((s.mem.read8 (input s + 1#64)).zeroExtend 16).zeroExtend 64) (sitePC s.pc 6)
      have wide (x : BitVec 8) : (x.zeroExtend 16).zeroExtend 64 = x.zeroExtend 64 :=
        BitVec.setWidth_setWidth (by decide : ¬(16 < 8 ∧ 16 < 64))
      rw [wide]
    exact ⟨outcome ▸ before.append tag, outcome ▸ c6⟩

end Discv5.ShellEndpoint.ARM64
