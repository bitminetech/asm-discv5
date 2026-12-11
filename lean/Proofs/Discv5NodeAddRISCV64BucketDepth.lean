import Proofs.Discv5NodeAddRISCV64BucketScalar
import Proofs.Discv5NodeAddRISCV64StackDepthPath
import Proofs.Discv5BucketRISCV64Run

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access observe entryTrace spillTrace invokeTrace adjustTrace exitTrace restoreTrace)

set_option maxRecDepth 30000

private theorem bucket_delta_offset (base off : Address) (e : Access)
    (pc : e.pc = childPC base .bucket + off) :
    bucketDelta base e = (if off = 0#64 then -112#64 else if off = 78#64 then 112#64 else 0#64) := by
  unfold bucketDelta stackDeltaAt
  have enter : e.pc = childPC base .bucket ↔ off = 0#64 := by
    rw [pc]
    conv => lhs; rhs; rw [← BitVec.add_zero (childPC base .bucket)]
    rw [BitVec.add_right_inj]
  have exit : e.pc = childPC base .bucket + 78#64 ↔ off = 78#64 := by
    rw [pc,BitVec.add_right_inj]
  simp only [enter,exit]

private theorem bucket_spills_delta (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ spillTrace s (childPC base .bucket) n, bucketDelta base e = 0#64 := by
  induction n with
  | zero => simp [spillTrace]
  | succ n ih =>
    intro e present
    rw [spillTrace,dif_pos (by omega)] at present
    rcases List.mem_append.mp present with earlier | last
    · exact ih (by omega) e earlier
    · rw [List.mem_singleton.mp last]
      rw [bucket_delta_offset base (BitVec.ofNat 64 (2 + 2*n)) _ rfl]
      have off : (BitVec.ofNat 64 (2 + 2*n)).toNat = 2 + 2*n := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have notZero : BitVec.ofNat 64 (2+2*n) ≠ 0#64 := by
        intro h
        have eq := congrArg BitVec.toNat h
        rw [off] at eq
        change 2 + 2*n = 0 at eq
        omega
      have notPop : BitVec.ofNat 64 (2+2*n) ≠ 78#64 := by
        intro h
        have eq := congrArg BitVec.toNat h
        rw [off] at eq
        change 2 + 2*n = 78 at eq
        omega
      simp only [if_neg notZero,if_neg notPop]

theorem bucket_entry_depth (s : Machine) (base : Address) :
    StackDepthPath (bucketDelta base) 144 (entryTrace s (childPC base .bucket)) 256 := by
  unfold entryTrace
  have start : bucketDelta base (observe (childPC base .bucket) (Discv5.Bucket.RISCV64.siteAt 0) 0) =
      -112#64 := by
    rw [bucket_delta_offset base 0 _ (by change childPC base .bucket = childPC base .bucket + 0#64; rw [BitVec.add_zero])]
    decide
  exact .next (m := 256) (by decide) (by rw [start]; decide)
    ((StackDepthPath.fixed (by decide) (bucket_spills_delta s base 13 (by decide))).append
      (StackDepthPath.fixed (by decide) (by
        intro e member
        simp only [invokeTrace,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        · rw [bucket_delta_offset base 28 _ rfl]; decide
        · rw [bucket_delta_offset base 32 _ rfl]; decide)))

theorem bucket_resume_depth (s : Machine) (base distance : Address) :
    StackDepthPath (bucketDelta base) 256
      (adjustTrace (childPC base .bucket) distance ++ exitTrace s (childPC base .bucket)) 144 := by
  have adjust : StackDepthPath (bucketDelta base) 256 (adjustTrace (childPC base .bucket) distance) 256 := by
    apply StackDepthPath.fixed (by decide)
    intro e member
    unfold adjustTrace at member
    rcases List.mem_cons.mp member with rfl | later
    · rw [bucket_delta_offset base 36 _ rfl]; decide
    · rcases List.mem_cons.mp later with rfl | branch
      · rw [bucket_delta_offset base 40 _ rfl]; decide
      · split at branch
        · rw [List.mem_singleton.mp branch]
          rw [bucket_delta_offset base 50 _ rfl]; decide
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at branch
          rcases branch with rfl | rfl
          · rw [bucket_delta_offset base 44 _ rfl]; decide
          · rw [bucket_delta_offset base 48 _ rfl]; decide
  apply adjust.append
  unfold exitTrace
  have restore : StackDepthPath (bucketDelta base) 256
      (restoreTrace s (childPC base .bucket) 13 (by decide)) 256 := by
    apply StackDepthPath.fixed (by decide)
    intro e member
    unfold Discv5.Bucket.RISCV64.restoreTrace at member
    obtain ⟨(index : Fin 13),_,rfl⟩ := List.mem_map.mp member
    rw [bucket_delta_offset base (BitVec.ofNat 64 (52 + 2*Fin.val index)) _ rfl]
    have toNat : (BitVec.ofNat 64 (52 + 2*Fin.val index)).toNat = 52 + 2*Fin.val index := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := index.isLt; omega)]
    have notZero : BitVec.ofNat 64 (52+2*Fin.val index) ≠ 0#64 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [toNat] at eq
      change 52 + 2*Fin.val index = 0 at eq
      omega
    have notPop : BitVec.ofNat 64 (52+2*Fin.val index) ≠ 78#64 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [toNat] at eq
      change 52 + 2*Fin.val index = 78 at eq
      have := index.isLt
      omega
    simp only [if_neg notZero,if_neg notPop]
  apply restore.append
  exact .next (m := 144) (by decide) (by rw [bucket_delta_offset base 78 _ rfl]; decide)
    (.next (m := 144) (by decide) (by rw [bucket_delta_offset base 80 _ rfl]; decide) (.done (by decide)))

end Discv5.NodeAdd.RISCV64
