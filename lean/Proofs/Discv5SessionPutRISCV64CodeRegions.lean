import Proofs.Discv5SessionPutRISCV64Control
import Proofs.Discv5SessionPutRISCV64Loans
import Requirements.Discv5SessionPutRISCV64Boundary
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.SessionPut.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem find_target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (findTarget base).toNat = base.toNat - 144 := by
  have enough := entry.below
  apply BitVec.toNat_sub_of_le
  change 144 ≤ base.toNat
  omega

theorem find_target_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (findTarget base).toNat % 4 = 0 := by
  rw [find_target_nat entry]
  have enough := entry.below
  have alignment := entry.aligned
  omega

theorem copy_target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (copyTarget base).toNat = base.toNat - 6080 :=
  BitVec.toNat_sub_of_le entry.below

theorem equal_target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat = base.toNat - 6032 := by
  rw [nested_compare_target]
  have enough := entry.below
  apply BitVec.toNat_sub_of_le
  change 6032 ≤ base.toNat
  omega

theorem find_geometry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (findCode base).Valid ∧ (equalCode base).Valid ∧ 5888 ≤ (findTarget base).toNat ∧
      (equalCode base).Disjoint (findCode base) := by
  have above := entry.below
  have safe := base.isLt
  have find := find_target_nat entry
  have equal := equal_target_nat entry
  refine ⟨?_, ?_, by omega, ?_⟩
  · change (findTarget base).toNat + 140 ≤ 2^64
    omega
  · change (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat + 36 ≤ 2^64
    omega
  · intro address equalInside findInside
    change (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat ≤ address.toNat ∧
      address.toNat < (Discv5.SessionFind.RISCV64.target (findTarget base)).toNat + 36 at equalInside
    change (findTarget base).toNat ≤ address.toNat ∧ address.toNat < (findTarget base).toNat + 140 at findInside
    omega

theorem copy_code_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (copyCode base).Valid := by
  change (copyTarget base).toNat + 20 ≤ 2^64
  rw [copy_target_nat entry]
  have := base.isLt
  omega

theorem context_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (contextLoan s) (Discv5.SessionFind.RISCV64.context s) 8 := by
  have valid : (contextLoan s).Valid := by
    change (scratch s + 8#64).toNat + 8 ≤ 2^64
    have := entry.contextValid
    rw [BitVec.toNat_add_of_lt (by change (scratch s).toNat + 8 < 2^64; omega)]
    change (scratch s).toNat + 8 + 8 ≤ 2^64
    omega
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    span_offset valid (offset := 0) (width := 8) (show 0 + 8 ≤ 8 by decide)

end Discv5.SessionPut.RISCV64
