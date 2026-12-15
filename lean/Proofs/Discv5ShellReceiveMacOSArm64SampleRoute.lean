import Proofs.Discv5ShellReceiveMacOSArm64ClockRoute
import Proofs.Discv5ShellReceiveMacOSArm64TimerRoute
import Proofs.Discv5ShellReceiveMacOSArm64Continuous

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def futurePlan (params : ClockInputs) (deadline sample tick : Address) :=
  let raw := params.raw tick
  if (raw / params.units).toNat < sample.toNat then
    Discv5.ShellReceive.MacOSWait.WaitPlan.immediate
  else remainingPlan (deadline * params.units) raw tick (params.numerator.zeroExtend 64)

theorem future_plan (params : ClockInputs) (deadline sample tick : Address)
    (future : firstGuardTarget params deadline sample = 23) :
    deadlinePlan params deadline sample tick = futurePlan params deadline sample tick := by
  by_cases high : params.high.toNat < deadline.toNat
  · simp [firstGuardTarget, high] at future
  by_cases elapsed : deadline.toNat ≤ sample.toNat
  · simp [firstGuardTarget, high, elapsed] at future
  rw [deadlinePlan, if_neg high, if_neg elapsed]
  rfl

theorem future_guard_run {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 30) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (params : ClockInputs) (deadline sample tick : Address)
    (num : s.readReg64 (.gpr 9) = params.numerator.zeroExtend 64)
    (units : s.readReg64 (.gpr 10) = params.units)
    (raw : s.readReg64 (.gpr 11) = params.raw tick)
    (rounded : s.readReg64 (.gpr 12) = params.raw tick / params.units)
    (now : s.readReg64 (.gpr 22) = sample) (due : s.readReg64 (.gpr 23) = deadline)
    (value : s.readReg64 .x0 = tick) :
    ∃ t trace, trace.length ≤ 11 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      WaitTarget base t (futurePlan params deadline sample tick) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Kept s t := by
  let u := guardState base s 12 22 .CC 548
  obtain ⟨front,n,step,left,active,memory,stack,regs,_⟩ :=
    guard_segment image live outside ⟨30, by decide⟩ ⟨31, by decide⟩ rfl pc
      12 22 .CC 548 (by decide +kernel) (by decide +kernel)
  have jump : u.pc = if (s.readReg64 (.gpr 12)).toNat < (s.readReg64 (.gpr 22)).toNat
      then s.pc + 552 else s.pc + 8 := sample_wrap_dispatch base s
  rw [rounded, now, pc] at jump
  dsimp only [futurePlan]
  split
  · rename_i wrap
    rw [if_pos wrap] at jump
    refine ⟨u,front,by omega,step,left,?_,active,memory,stack,Kept.of_regs regs⟩
    change u.pc = sitePC base 168
    rw [jump]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  · rename_i later
    rw [if_neg later] at jump
    have next : u.pc = sitePC base 32 := by
      rw [jump]
      simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    change u.mem = _ at memory
    change u.regs = _ at regs
    have loaded : Loaded Linked.words base u.mem := by rwa [memory]
    have keep (r : BitVec 5) : u.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
      by simp [State.readReg64, regs]
    have keepTick : u.readReg64 .x0 = tick := (keep 0).trans value
    have positive : u.readReg64 (.gpr 9) ≠ 0 := by
      rw [keep, num]
      intro z
      have nat := congrArg BitVec.toNat z
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at nat
      exact Nat.ne_of_gt params.numeratorPositive nat
    obtain ⟨t,tail,m,run,right,goal,done,finalMem,finalSP,kept⟩ :=
      gap_route loaded active next outside positive
    rw [keepTick, keep, keep, keep, keep, due, units, raw, num] at goal
    refine ⟨t, _, ?_, step.append run, left.append right, goal, done, finalMem.trans memory, finalSP.trans stack,
      (Kept.of_regs regs).trans kept⟩
    rw [List.length_append,n]
    omega

end Discv5.ShellReceive.MacOS.ARM64
