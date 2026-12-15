import Proofs.Discv5ShellReceiveMacOSArm64ClockRound
import Proofs.Discv5ShellReceiveMacOSArm64HorizonRun
import Proofs.Discv5ShellReceiveMacOSArm64Arguments

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def roundInstruction (i : Fin 4) := clockRoundBlock[i.val]'i.isLt

theorem round_run {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 35) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (positive : s.readReg64 (.gpr 9) ≠ 0) :
    let t := machinePrefix base s clockRoundBlock 4
    ∃ trace, trace.length = 4 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      t.pc = sitePC base 39 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 12) = nativeRound (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 9)) := by
  have four (n : Nat) (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have block : Block base 35 4 (machinePrefix base s clockRoundBlock) roundInstruction := by
    refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n,h⟩
      rcases four n h with rfl | rfl | rfl | rfl <;> exact image
    · decide +kernel
    · rintro ⟨n,h⟩
      rcases four n h with rfl | rfl | rfl | rfl <;> rfl
    · rintro ⟨n,h⟩
      rcases four n h with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  obtain ⟨tr,len,run,next,active,quiet⟩ := block.accesses outside
    (fun o => o.read = none ∧ o.write = none) (by
      rintro ⟨n,h⟩
      rcases four n h with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩) 4 (by decide)
  obtain ⟨_, memory, _, stack, tick, delta⟩ := clock_round_exact base s positive
  exact ⟨tr,len,run,quiet,next,active,memory,stack,tick,delta⟩

open Discv5.ShellReceive.MacOSAbsoluteClock (modulus)

theorem carry_run {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 39) (outside : ∀ i : Slot, sitePC base i.val ≠ stop) :
    let tick := s.readReg64 .x0
    let delta := s.readReg64 (.gpr 12)
    ∃ t trace, trace.length = 2 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      t.pc = (if modulus ≤ tick.toNat + delta.toNat then sitePC base 166 else sitePC base 41) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 24) = tick + delta ∧ Kept s t := by
  have first := linked_step (stop := stop) image live (pc ▸ outside ⟨39, by decide⟩)
    ⟨39, by decide⟩ pc (instruction := addTick) (by decide +kernel)
  have after : (linkedProgram base).evalInst addTick s = afterAdd s := actual_add base s
  rw [after] at first
  have next : (afterAdd s).pc = sitePC base 40 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have last := linked_step (s := afterAdd s) (stop := stop) (base := base) image live
    (next ▸ outside ⟨40, by decide⟩) ⟨40, by decide⟩ next
    (instruction := chooseUnarmed) (by decide +kernel)
  have branch := actual_branch base s
  rw [actual_add] at branch
  have jump : (linkedProgram base).evalInst chooseUnarmed (afterAdd s) =
      (afterAdd s).setPC (if modulus ≤ (s.readReg64 .x0).toNat + (s.readReg64 (.gpr 12)).toNat
      then s.pc + 0x1fc else s.pc + 8) := branch
  rw [jump] at last
  refine ⟨_, _, rfl, first.append last, by
    intro o m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩, ?_, live, rfl, rfl, ?_, ⟨rfl,rfl,rfl⟩⟩
  · simp only [State.setPC, pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  · have sum (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
      apply BitVec.eq_of_toNat_eq
      change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).toNat % 2 ^ 64) = (a + b).toNat
      simp only [BitVec.zero_add, BitVec.toNat_add, BitVec.zeroExtend,
        BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm b.toNat a.toNat]
    exact sum (s.readReg64 .x0) (s.readReg64 (.gpr 12))

end Discv5.ShellReceive.MacOS.ARM64
