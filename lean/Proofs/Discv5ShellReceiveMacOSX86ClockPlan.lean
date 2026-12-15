import Proofs.Discv5ShellReceiveMacOSX86Decision
import Proofs.Discv5ShellReceiveMacOSWait

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOSWait
open Discv5.ShellReceive.MacOSAbsoluteClock

def intelScale : MacOSWait.Scale := ⟨1, 1, by decide, by decide, by decide, by decide⟩

def deadlinePlan (now deadline : Val) : WaitPlan :=
  if maxMillisecond.toNat < deadline.toNat then .infinite
  else if deadline.toNat ≤ now.toNat then .immediate
  else .timer ((deadline * 1000000).toNat)

set_option maxRecDepth 6000 in
theorem deadline_plan (tick : Nat) (now deadline : Val)
    (clock : now.toNat = intelScale.sample tick) :
    deadlinePlan now deadline = plan intelScale deadline.toNat (intelScale.sample tick) tick := by
  have raw : residue (tick % modulus) intelScale.numerator = tick % modulus := by
    simp [residue, intelScale]
  have sample : intelScale.sample tick = tick % modulus / 1000000 := by
    unfold MacOSWait.Scale.sample
    rw [raw]
    rfl
  unfold deadlinePlan plan
  simp only [intel_horizon_exact, raw, clock]
  change (if horizon 1 < deadline.toNat then _ else _) =
    (if horizon 1 < deadline.toNat then _ else _)
  split
  · rename_i large
    rfl
  · rename_i within
    split
    · rename_i due
      rfl
    · rename_i future
      have normal : ¬tick % modulus / (intelScale.denominator * 1000000) < intelScale.sample tick := by
        rw [sample]
        exact Nat.not_lt.mpr (Nat.le_refl _)
      rw [if_neg normal]
      have later : ¬threshold deadline.toNat 1 ≤ tick % modulus := by
        intro reached
        have d : deadline.toNat ≤ tick % modulus / 1000000 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr reached
        exact future (sample.symm ▸ d)
      rw [if_neg (show ¬threshold deadline.toNat intelScale.denominator ≤ tick % modulus from later)]
      have stepUnit (n : Nat) : stepsTo n 1 = n := by simp [stepsTo, Nat.mod_one]
      have sum : tick % modulus + stepsTo (threshold deadline.toNat intelScale.denominator -
          tick % modulus) intelScale.numerator = threshold deadline.toNat 1 := by
        change tick % modulus + stepsTo (threshold deadline.toNat 1 - tick % modulus) 1 = _
        rw [stepUnit]
        omega
      rw [sum]
      have rounded := intel_absolute_tick deadline (Nat.le_of_not_gt within)
      have fits : threshold deadline.toNat 1 < modulus := rounded ▸ (deadline * 1000000).isLt
      rw [if_neg (Nat.not_le_of_gt fits), rounded]

end Discv5.ShellReceive.MacOS.X86_64
