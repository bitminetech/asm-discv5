import Proofs.Discv5EntrySetRISCV64ScanLoop

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-- A missing key at capacity takes the rejection path without writing the table. -/
theorem full_decision {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 76 t ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  let n := mappedBytes (view p initial) (countAddress initial) 8
  have nNat : n.toNat = 16 := by simpa [n,count,capacity] using full
  by_cases last : index = count p initial
  · have c : Cursor p initial base 42 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 104
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged
  · have c : Cursor p initial base 45 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (46 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 96
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged

/-- A missing key with capacity reaches either append or the shift loop. -/
theorem space_decision {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (space : count p initial < capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧
      Cursor p initial base (if index = count p initial then 58 else 47) t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem := by
  let n := mappedBytes (view p initial) (countAddress initial) 8
  have nNat : n.toNat < 16 := by simpa [n,count,capacity] using space
  by_cases last : index = count p initial
  · have c : Cursor p initial base 42 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = false := by simp [show ¬16 ≤ n.toNat by omega]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (44 : SiteIndex)) entry .x23 .x17 n 16 false false 104
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    obtain ⟨d,cd⟩ := cb.jumpAt (j := (58 : SiteIndex)) entry 44 rfl rfl
    refine ⟨_,_,(a.append b).append d,by simpa [last] using cd,?_,?_⟩
    · intro r pc next temp
      simp [jumpTo,prepared,writeAdvance,Gpr.write,read_put_other,pc,next,temp]
    · exact exit.memory
  · have c : Cursor p initial base 45 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (46 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = false := by simp [show ¬16 ≤ n.toNat by omega]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (47 : SiteIndex)) entry .x23 .x17 n 16 false false 96
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by simpa [last] using cb,?_,?_⟩
    · intro r pc next temp
      simp [jumpTo,prepared,writeAdvance,Gpr.write,read_put_other,pc,next,temp]
    · exact exit.memory

end Discv5.EntrySet.RISCV64
