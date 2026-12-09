import Proofs.Discv5EntrySetRISCV64ProbeCount
import Proofs.Discv5EntrySet

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem counted_compare_slot {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 178 ∧
      CompareExit p initial base i (keyScan (readSlot p initial initial i).key (input p initial).key) t := by
  have bound : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
  obtain ⟨first,u,run,lenFirst,probe⟩ := counted_prepare_probe entry head inside
  obtain ⟨middle,v,follow,lenMiddle,ready⟩ := counted_compare_start entry probe bound
  let left := (readSlot p initial initial i).key
  let right := (input p initial).key
  have leftLength : left.length = ((view p initial).byteAt (slotAddress initial i)).toNat := by
    simp [left,readSlot,bytes,slotByte]
  have rightLength : right.length = (keyLoan initial).size := by simp [right,input,bytes]
  have leftByte (k : Nat) (fit : k < left.length) : left[k].toBitVec =
      (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    simp [left,readSlot,bytes,keyOffset]
  have rightByte (k : Nat) (fit : k < right.length) : right[k].toBitVec =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k) := by
    simp [right,input,bytes]
  let fuel := (keyLoan initial).size + 1
  obtain ⟨last,t,finish,lenLast,exit⟩ := counted_compare_loop entry ready bound (by omega) fuel (by simp [fuel])
  have correct := comparison_reference (i := i) (j := 0) (fuel := fuel) left right leftLength rightLength
    leftByte rightByte (by omega) (by omega) (by simp [fuel,rightLength])
  simp only [List.drop_zero] at correct
  rw [correct] at exit
  have keyBound := entry.keySize.2
  simp [keyCapacity] at keyBound
  exact ⟨_,t,(run.append follow).append finish,by simp only [List.length_append]; simp [fuel] at lenLast; omega,exit⟩

end Discv5.EntrySet.RISCV64
