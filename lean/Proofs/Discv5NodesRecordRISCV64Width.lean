import Proofs.Discv5NodesRecordWidth
import Proofs.Discv5RLPHeaderRISCV64Execute

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline Discv5.RLPHeader
open Discv5.RLPHeader.RISCV64 (lengthBytes_zero lengthBytes_shift)

/-- The RV64 loop increments the prefix counter, shifts out one byte and
branches on the shifted value. The loop executes at least once. -/
inductive Count : Address → Address → Nat → Address → Prop where
  | last {n k : Address} : n >>> 8 = 0#64 → Count n k 1 (k + 1)
  | more {n k out : Address} {i : Nat} : n >>> 8 ≠ 0#64 → Count (n >>> 8) (k + 1) i out → Count n k (i+1) out

theorem count (n k : Address) (nz : n ≠ 0#64) :
    Count n k (lengthBytes n) (k + BitVec.ofNat 64 (lengthBytes n)) := by
  have pos : lengthBytes n ≠ 0 := fun h => nz ((lengthBytes_zero n).mp h)
  have smaller := lengthBytes_shift n
  by_cases last : n >>> 8 = 0#64
  · have := (lengthBytes_zero _).mpr last
    rw [show lengthBytes n = 1 by omega]
    exact Count.last last
  · have next := count (n >>> 8) (k+1) last
    have eq : lengthBytes n = lengthBytes (n >>> 8) + 1 := by omega
    rw [eq, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (lengthBytes (n >>> 8))),
      ← BitVec.add_assoc]
    exact Count.more last next
termination_by lengthBytes n
decreasing_by omega

theorem width (n : Address) (long : 55 < n.toNat) :
    Count n 1 (lengthBytes n) (BitVec.ofNat 64 (prefixWidth n)) ∧ lengthBytes n ≤ 8 := by
  have nz : n ≠ 0#64 := by intro e; rw [e] at long; contradiction
  rw [prefixWidth, if_neg (by omega), BitVec.ofNat_add, BitVec.add_comm]
  exact ⟨count n 1 nz,lengthBytes_bound n⟩

end Discv5.NodesRecord.RISCV64
