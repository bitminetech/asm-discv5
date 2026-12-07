import Proofs.Discv5ShellSockaddrARM64Step

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def inputPort (s : State) : Address := s.mem.read64 (input s)

def reversedPort (s : State) : Address := ((rev16_64 (inputPort s)).truncate 32).zeroExtend 64

def tagLoaded (s : State) : State := writeAt s 9 (tag s) (sitePC s.pc 1)
def portLoaded (s : State) : State := writeAt (tagLoaded s) 10 (inputPort s) (sitePC s.pc 2)
def portReversed (s : State) : State := writeAt (portLoaded s) 10 (reversedPort s) (sitePC s.pc 3)

def clearedPart (s : State) : State :=
  memoryAt (portReversed s) ((s.mem.write64 (output s) 0).write64 (output s + 8#64) 0) (sitePC s.pc 4)

def cleared (s : State) : State :=
  memoryAt (clearedPart s) (((clearedPart s).mem.write64 (output s + 16#64) 0).write64
    (output s + 24#64) 0) (sitePC s.pc 5)

def plain (s : State) (i : Nat) : Observation := ⟨sitePC s.pc i, none, none⟩
def reading (s : State) (i offset width : Nat) : Observation :=
  ⟨sitePC s.pc i, some (input s + BitVec.ofNat 64 offset, width), none⟩
def writing (s : State) (i offset width : Nat) : Observation :=
  ⟨sitePC s.pc i, none, some (output s + BitVec.ofNat 64 offset, width)⟩

def prepareTrace (s : State) : List Observation :=
  [reading s 0 8 8, reading s 1 0 8, plain s 2, writing s 3 0 16, writing s 4 16 16]

theorem clearedPart_frame (s : State) : Frame (output s) s.mem (clearedPart s).mem := by
  have frame := pair_frame (base := output s) s.mem 0 0 0 (by decide)
  simpa only [BitVec.add_zero] using frame

theorem cleared_frame (s : State) : Frame (output s) s.mem (cleared s).mem :=
  Discv5.ENREndpoint.ARM64.Frame.trans (clearedPart_frame s)
    (pair_frame (base := output s) (clearedPart s).mem 16 0 0 (by decide))

theorem prepare {profile : Profile} {s : State} (entry : Entry profile s) :
    Segment profile s.pc (continuation s) s (prepareTrace s) (cleared s) := by
  let site (i : Nat) (bound : i < profile.words.length) : Fin profile.words.length := ⟨i, bound⟩
  have fit (i : Nat) (small : i < 5) : i < profile.words.length := by
    cases profile
    · exact Nat.lt_trans small (by decide)
    · exact Nat.lt_trans small (by decide)
    · exact Nat.lt_trans small (by decide)
  have noWrites := Discv5.ENREndpoint.ARM64.Frame.refl (output s) s.mem
  have load1 := (read_slice entry noWrites 8 8 (by decide)).1
  have load2 := (read_slice entry noWrites 0 8 (by decide)).1
  have write0 := write_slice entry noWrites 0 8 (by decide)
  have write8 := write_slice entry noWrites 8 8 (by decide)
  have write16 := write_slice entry (clearedPart_frame s) 16 8 (by decide)
  have write24 := write_slice entry (clearedPart_frame s) 24 8 (by decide)
  have first : (program profile s.pc).evalInst (instructions profile)[0]! s = tagLoaded s := by
    change (program profile s.pc).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8)) s = _
    exact eval_load64 profile s.pc s 9 0 8 load1
  have second : (program profile s.pc).evalInst (instructions profile)[1]! (tagLoaded s) = portLoaded s := by
    change (program profile s.pc).evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 0)) (tagLoaded s) = _
    have step := eval_load64 profile s.pc (tagLoaded s) 10 0 0 load2
    change _ = writeAt (tagLoaded s) 10 (inputPort s) (sitePC s.pc 2)
    rw [step]
    change writeAt (tagLoaded s) 10 (s.mem.read64 (input s + 0#64))
      (sitePC s.pc 1 + 4#64) = _
    rw [BitVec.add_zero, site_advance]
    rfl
  have reversed : (program profile s.pc).evalInst (instructions profile)[2]! (portLoaded s) = portReversed s := by
    change (program profile s.pc).evalInst (.dataProc1 .W32 .REV16 (.gpr 10) (.gpr 10)) (portLoaded s) = _
    unfold Program.evalInst execInstWithSvc execDataProc1
    have h (w : Address) :
        ((rev16_64 ((w.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64 =
          ((rev16_64 w).truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i bound
      simp only [rev16_64, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases shared : i < 32
      · by_cases first : i < 8
        · simp [shared, first, bound, show 8+i < 64 by omega, show 8+i < 32 by omega]
        · by_cases second : i < 16
          · simp [shared, first, second, bound, show i-8 < 8 by omega,
              show i-8 < 64 by omega, show i-8 < 32 by omega]
          · by_cases third : i < 24
            · simp [shared, first, second, third, bound, show ¬i-8 < 8 by omega,
                show i-8-8 < 8 by omega, show 24+(i-8-8) < 64 by omega,
                show 24+(i-8-8) < 32 by omega]
            · simp [shared, first, second, third, bound, show ¬i-8 < 8 by omega,
                show ¬i-8-8 < 8 by omega, show i-8-8-8 < 8 by omega,
                show 16+(i-8-8-8) < 64 by omega, show 16+(i-8-8-8) < 32 by omega]
      · simp [shared]

    simp [portLoaded, portReversed, writeAt, reversedPort, State.readReg, State.readReg32,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.write, RegFile.read, h, site_advance]
  have clear1 : (program profile s.pc).evalInst (instructions profile)[3]! (portReversed s) = clearedPart s := by
    change (program profile s.pc).evalInst (.stp .W64 .xzr .xzr (.Offset (.gpr 2) 0)) (portReversed s) = _
    have extra : (portReversed s).mem.canWrite ((portReversed s).readReg64 .x2 + 0#64 + 8#64) 8 = true := by
      rw [BitVec.add_zero]
      exact write8
    rw [eval_store_pair profile s.pc (portReversed s) .xzr .xzr 2 0 write0 extra]
    change memoryAt (portReversed s)
      ((s.mem.write64 (output s + 0#64) 0).write64 (output s + 0#64 + 8#64) 0)
      (sitePC s.pc 3 + 4#64) = _
    rw [BitVec.add_zero, site_advance]
    rfl
  have clear2 : (program profile s.pc).evalInst (instructions profile)[4]! (clearedPart s) = cleared s := by
    change (program profile s.pc).evalInst (.stp .W64 .xzr .xzr (.Offset .x2 16)) (clearedPart s) = _
    rw [eval_store_pair _ _ _ _ _ _ _ (by exact write16) (by simpa only [BitVec.add_assoc] using write24)]
    rw [BitVec.add_assoc, show (clearedPart s).pc = sitePC s.pc 4 from rfl, site_advance]
    rfl
  have h0 := retire entry (site 0 (fit 0 (by decide))) (by change s.pc = s.pc + 0#64; rw [BitVec.add_zero]) entry.running noWrites first
  have h1 := retire (current := tagLoaded s) entry (site 1 (fit 1 (by decide))) rfl entry.running noWrites second
  have h2 := retire (current := portLoaded s) entry (site 2 (fit 2 (by decide))) rfl entry.running noWrites reversed
  have h3 := retire (current := portReversed s) entry (site 3 (fit 3 (by decide))) rfl entry.running noWrites clear1
  have h4 := retire (current := clearedPart s) entry (site 4 (fit 4 (by decide))) rfl entry.running (clearedPart_frame s) clear2
  have e0 : observe (instructions profile)[0]! s = reading s 0 8 8 := by
    change (⟨s.pc, some (input s + 8#64, 8), none⟩ : Observation) =
      ⟨s.pc + 0#64, some (input s + 8#64, 8), none⟩
    rw [BitVec.add_zero]
  change Segment profile s.pc (continuation s) s [observe (instructions profile)[0]! s] (tagLoaded s) at h0
  rw [e0] at h0
  change Segment profile s.pc (continuation s) (tagLoaded s) [reading s 1 0 8] (portLoaded s) at h1
  change Segment profile s.pc (continuation s) (portLoaded s) [plain s 2] (portReversed s) at h2
  change Segment profile s.pc (continuation s) (portReversed s) [writing s 3 0 16] (clearedPart s) at h3
  change Segment profile s.pc (continuation s) (clearedPart s) [writing s 4 16 16] (cleared s) at h4
  exact h0.append (h1.append (h2.append (h3.append h4)))

end Discv5.ShellSockaddr.ARM64
