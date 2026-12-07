import Models.Discv5IPLANARM64Path
import Proofs.Discv5IPLANARM64

namespace Discv5.IPLAN.ARM64

set_option linter.unusedSimpArgs false

open Arm64

private theorem v4Plan_lan (a b : BitVec 8) : (v4Plan a b).lan = ipv4Branches a b := by
  by_cases h127 : a = 127#8
  · simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127]
  · by_cases h10 : a = 10#8
    · simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127, h10]
    · by_cases h172 : a = 172#8
      · by_cases h : b &&& 0xf0#8 = 0x10#8 <;>
          simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127, h10, h172, h]
      · by_cases h192 : a = 192#8
        · by_cases h : b = 168#8 <;> simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127, h10, h172, h192, h]
        · by_cases h169 : a = 169#8
          · by_cases h : b = 254#8 <;>
              simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127, h10, h172, h192, h169, h]
          · simp [v4Plan, v4Test127, v4Test10, v4Test172, v4Test192, v4Test169, Plan.prepend, ipv4Branches, planResult, h127, h10, h172, h192, h169]

theorem plan_reference (family : BitVec 64) (a : AddressBytes) :
    (if (plan family a).lan then (1 : BitVec 64) else 0) = reference family a := by
  rw [← branches_reference]
  suffices (plan family a).lan = classifyBranches family a by rw [this]
  by_cases ip4 : family = 4#64
  · simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, Plan.prepend, v4Plan_lan]
  · by_cases nonzero : a.first ≠ 0#64
    · by_cases privateIP : a.firstByte &&& 0xfe#8 = 0xfc#8
      · simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, nonzero, privateIP, planResult]
      · by_cases prefixFE : a.firstByte = 254#8
        · by_cases ll : a.secondByte &&& 0xc0#8 = 0x80#8 <;>
            simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, nonzero, privateIP, prefixFE, ll, planResult]
        · simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, nonzero, privateIP, prefixFE, planResult]
    · by_cases loopback : a.last = 0x0100000000000000#64
      · simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, nonzero, loopback, planResult]
      · by_cases mapped : a.last.extractLsb' 0 32 = 0xffff0000#32 <;>
          simp [plan, v6Plan, v6Nonzero, v6TestFe, v6LinkLocal, v6Zero, v6Mapped, Plan.prepend, classifyBranches, ip4, nonzero, loopback, mapped, planResult, Plan.prepend, v4Plan_lan, AddressBytes.mappedFirst, AddressBytes.mappedSecond]

private theorem v4_direct_path (a b : BitVec 8) :
    pathFits ([0,1,2,3] ++ (v4Plan a b).slots) = true ∧ (v4Plan a b).slots.length ≤ 16 := by
  unfold v4Plan v4Test127 v4Test10 v4Test172 v4Test192 v4Test169
  repeat' split
  all_goals first | decide +kernel | (by_cases h : b = 254#8 <;> simp [h, planResult, Plan.prepend] <;> decide +kernel)

private theorem v4_mapped_path (a b : BitVec 8) :
    pathFits ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] ++ (v4Plan a b).slots) = true := by
  unfold v4Plan v4Test127 v4Test10 v4Test172 v4Test192 v4Test169
  repeat' split
  all_goals first | decide +kernel | (by_cases h : b = 254#8 <;> simp [h, planResult, Plan.prepend] <;> decide +kernel)

theorem plan_static (family : BitVec 64) (a : AddressBytes) :
    pathFits (plan family a).slots = true ∧ (plan family a).slots.length ≤ 33 := by
  unfold plan v6Plan v6Nonzero v6TestFe v6LinkLocal v6Zero v6Mapped
  split <;> rename_i family4
  · exact ⟨(v4_direct_path _ _).1, by
      simp only [Plan.prepend, List.length_append]
      have h := (v4_direct_path a.firstByte a.secondByte).2
      change 4 + (v4Plan a.firstByte a.secondByte).slots.length ≤ 33
      omega⟩
  split <;> rename_i lower
  · repeat' split
    all_goals decide +kernel
  split <;> rename_i loopback
  · decide +kernel
  split
  · exact ⟨v4_mapped_path _ _, by
      simp only [Plan.prepend, List.length_append]
      have count := (v4_direct_path (a.last.extractLsb' 32 8) (a.last.extractLsb' 40 8)).2
      simp only [List.length_cons, List.length_nil]
      omega⟩
  · decide +kernel

end Discv5.IPLAN.ARM64
