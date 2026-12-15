import Proofs.Discv5ShellReceiveMacOSArm64RoundRun
import Proofs.Discv5ShellReceiveMacOSArm64GapRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus)

def WaitTarget (base : Address) (s : State) : WaitPlan → Prop
  | .immediate => s.pc = sitePC base 168
  | .infinite => s.pc = sitePC base 166
  | .timer tick => s.pc = sitePC base 41 ∧ (s.readReg64 (.gpr 24)).toNat = tick

def clockDestination (tick delta : Address) : WaitPlan :=
  if modulus ≤ tick.toNat + delta.toNat then .infinite else .timer (tick + delta).toNat

theorem round_route {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 35) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (positive : s.readReg64 (.gpr 9) ≠ 0) :
    let delta := nativeRound (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 9))
    ∃ t trace, trace.length = 6 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      WaitTarget base t (clockDestination (s.readReg64 .x0) delta) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Kept s t := by
  obtain ⟨math, n, run, left, next, active, memory, stack, tick, rounded⟩ :=
    round_run image live pc outside positive
  let u := machinePrefix base s clockRoundBlock 4
  have loaded : Loaded Linked.words base u.mem := by
    change u.mem = _ at memory
    rwa [memory]
  obtain ⟨t, test, m, branch, right, reached, done, finalMem, finalSP, result, kept⟩ :=
    carry_run loaded active next outside
  refine ⟨t, _, ?_, run.append branch, left.append right, ?_, done, finalMem.trans memory, finalSP.trans stack,
    Kept.trans (u := u) ⟨rfl,rfl,rfl⟩ kept⟩
  · rw [List.length_append,n,m]
  · rw [tick, rounded] at reached result
    dsimp only [clockDestination]
    split
    · rename_i wrap
      rw [if_pos wrap] at reached
      exact reached
    · rename_i fits
      rw [if_neg fits] at reached
      exact ⟨reached, congrArg BitVec.toNat result⟩

def remainingPlan (target raw tick num : Address) : WaitPlan :=
  if target.toNat ≤ raw.toNat then .immediate
  else clockDestination tick (nativeRound (target - raw) num)

theorem gap_route {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 32) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (positive : s.readReg64 (.gpr 9) ≠ 0) :
    let target := s.readReg64 (.gpr 23) * s.readReg64 (.gpr 10)
    let raw := s.readReg64 (.gpr 11)
    ∃ t trace, trace.length ≤ 9 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      WaitTarget base t (remainingPlan target raw (s.readReg64 .x0) (s.readReg64 (.gpr 9))) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Kept s t := by
  obtain ⟨front,n,prefixRun,left,reached,diff,num,tick,memory,stack,active⟩ :=
    gap_run image live pc outside
  have saved : Kept s (gapState base s) := by
    unfold gapState
    dsimp only
    change Kept s (if _ then _ else _)
    split <;> exact ⟨rfl,rfl,rfl⟩
  dsimp only [remainingPlan]
  split
  · rename_i expired
    rw [if_pos expired] at reached
    exact ⟨_, front, by omega, prefixRun, left, reached, active, memory, stack, saved⟩
  · rename_i ahead
    rw [if_neg ahead] at reached
    have loaded : Loaded Linked.words base (gapState base s).mem := by rwa [memory]
    obtain ⟨t,tail,m,suffixRun,right,goal,done,finalMem,finalSP,kept⟩ :=
      round_route loaded active reached outside (num ▸ positive)
    rw [tick, diff, num] at goal
    refine ⟨t, _, ?_, prefixRun.append suffixRun, left.append right, goal, done, finalMem.trans memory, finalSP.trans stack,
      saved.trans kept⟩
    rw [List.length_append,n,m]
    decide

end Discv5.ShellReceive.MacOS.ARM64
