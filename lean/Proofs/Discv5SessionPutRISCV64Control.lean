import Proofs.Discv5SessionPutRISCV64Decode

namespace Discv5.SessionPut.RISCV64
open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.SessionFind.RISCV64 (retireDecoded)

theorem image_length : image.length = 204 := by decide +kernel

theorem find_call_target (base : Address) :
    (base + 34#64) + (-178#64) = findTarget base := by
  rw [findTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem first_copy_call_target (base : Address) :
    (base + 104#64) + (-6184#64) = copyTarget base := by
  rw [copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem second_copy_call_target (base : Address) :
    (base + 118#64) + (-6198#64) = copyTarget base := by
  rw [copyTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem nested_compare_target (base : Address) :
    Discv5.SessionFind.RISCV64.target (findTarget base) = base - 6032#64 := by
  simp only [Discv5.SessionFind.RISCV64.target, findTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem scan_taken (base : Address) : base + 90#64 + (-24#64) = base + 66#64 := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem empty_slot_taken (base : Address) : base + 70#64 + 26#64 = base + 96#64 := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

theorem hit_taken (base : Address) : base + 40#64 + 56#64 = base + 96#64 := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

end Discv5.SessionPut.RISCV64
