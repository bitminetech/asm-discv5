import ImportedProofs.Discv5ENRDecode.RISCV64.OrderLoop

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {u v t : CPU} {p q : Plan} {a b : Addr} {i : Nat} {left right : List UInt8}

theorem width_bound (linked : LinkedImage) (l r i : Nat) :
    (widthPlan linked l r i).steps ≤ 3 := by
  unfold widthPlan
  split_ifs <;> simp [Plan.join, plan272, plan276, plan280, plan282]

theorem compare_bound (linked : LinkedImage) (a b : Addr) (i : Nat) (x y : UInt8) :
    (comparePlan linked a b i x y).steps ≤ 8 := by
  unfold comparePlan
  split_ifs <;> simp [Plan.join, plan286, plan306, plan310]

theorem order_bound (linked : LinkedImage) (a b : Addr) (left right : List UInt8) (i : Nat) :
    (orderPlan linked a b left right i).steps ≤ 11 * (left.length - i + 1) := by
  have w := width_bound linked left.length right.length i
  rw [orderPlan]
  by_cases l : i < left.length
  · simp only [dif_pos l]
    by_cases r : i < right.length
    · simp only [dif_pos r]
      have c := compare_bound linked a b i left[i] right[i]
      by_cases eq : left[i] = right[i]
      · have rest := order_bound linked a b left right (i + 1)
        simp only [if_pos eq, Plan.join]
        omega
      · simp only [if_neg eq, Plan.join]
        omega
    · simp only [dif_neg r]
      omega
  · simp only [dif_neg l]
    omega
termination_by left.length - i

end Discv5.ENRDecode.RISCV64
