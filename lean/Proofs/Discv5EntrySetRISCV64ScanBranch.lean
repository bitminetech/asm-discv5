import Proofs.Discv5EntrySetRISCV64ScanStart
import Proofs.Discv5EntrySetRISCV64Control

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

structure ScanHead (p : Placement) (initial : Machine) (base : Address) (i : Nat) (s : Machine) : Prop where
  cursor : Cursor p initial base 21 s
  indexBound : i ≤ count p initial
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 i)
  length : s.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8)
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  memory : s.mem = (spillMemory p initial 13).mem
  unchanged : ∀ a, Readable initial a → ¬(stack initial).Contains a →
    (view p s).byteAt a = (view p initial).byteAt a

theorem initial_head {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ ScanHead p s base 0 t := by
  obtain ⟨trace,t,run,cursor,state,key,keySize,value,valueSize,index,length,memory,unchanged⟩ := scan_start entry
  exact ⟨trace,t,run,cursor,Nat.zero_le _,index,length,state,key,keySize,value,valueSize,memory,unchanged⟩

theorem scan_more {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (more : i < count p initial) :
    Replay base (link initial) s [observation s base 21] (jumpTo s (sitePC base 22)) ∧
      Cursor p initial base 22 (jumpTo s (sitePC base 22)) := by
  have small : i < 2^64 := by have h := entry.countBound; simp [capacity] at h; omega
  have test : (decide ((mappedBytes (view p initial) (countAddress initial) 8).toNat ≤
      (BitVec.ofNat 64 i).toNat)) = false := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, count] at more ⊢
    omega
  exact head.cursor.orderAt (j := (22 : SiteIndex)) entry .x22 .x23 (BitVec.ofNat 64 i)
    (mappedBytes (view p initial) (countAddress initial) 8) false false 72
    (by simpa [prepared,Gpr.read,read_put_other] using head.index)
    (by simpa [prepared,Gpr.read,read_put_other] using head.length) rfl test rfl

theorem scan_end {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (done : i = count p initial) :
    Replay base (link initial) s [observation s base 21] (jumpTo s (sitePC base 42)) ∧
      Cursor p initial base 42 (jumpTo s (sitePC base 42)) := by
  have small : i < 2^64 := by have h := entry.countBound; simp [capacity] at h; omega
  have test : (decide ((mappedBytes (view p initial) (countAddress initial) 8).toNat ≤
      (BitVec.ofNat 64 i).toNat)) = true := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, count] at done ⊢
    omega
  exact head.cursor.orderAt (j := (42 : SiteIndex)) entry .x22 .x23 (BitVec.ofNat 64 i)
    (mappedBytes (view p initial) (countAddress initial) 8) false true 72
    (by simpa [prepared,Gpr.read,read_put_other] using head.index)
    (by simpa [prepared,Gpr.read,read_put_other] using head.length) rfl test rfl

end Discv5.EntrySet.RISCV64
