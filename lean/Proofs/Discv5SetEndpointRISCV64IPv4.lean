import Proofs.Discv5SetEndpointRISCV64Family
import Proofs.Discv5SetEndpointRISCV64Invoke

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem ipv4_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ Cursor p s base 26 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3068#64) ∧ t.regs.get? .x12 = some 2 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 4 ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,r9,r18,r22,_,present,memory⟩ := family_dispatch entry
  have c20 : Cursor p s base 20 u := by simpa [family4] using c
  obtain ⟨a,c21⟩ := c20.moveAt (j := (21 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c22⟩ := c21.auipcAt (j := (22 : SiteIndex)) entry .x11 (-1) rfl rfl
  obtain ⟨d,c23⟩ := c22.addAt (j := (23 : SiteIndex)) entry .x11 .x11
    (sitePC base 21 + ((-1#20) ++ 0#12).signExtend 64) 982
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c24⟩ := c23.addAt (j := (24 : SiteIndex)) entry .x12 .zero 0 2 rfl rfl rfl
  obtain ⟨f,c25⟩ := c24.addAt (j := (25 : SiteIndex)) entry .x13 .x18 (endpointAddress s) 16
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18) rfl rfl
  obtain ⟨g,c26⟩ := c25.addAt (j := (26 : SiteIndex)) entry .x14 .zero 0 4 rfl rfl rfl
  refine ⟨_,_,(((((start.append a).append b).append d).append e).append f).append g,c26,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,memory]
  change base + 46#64 + (-4096#64) + 982#64 = base - 3068#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl
  exact memory

theorem entry_set_halfword {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Sail.BitVec.access (entrySetPC base) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (base - 544#64).toNat % 2 = 0
  rw [BitVec.toNat_sub_of_le (show (544#64).toNat ≤ base.toNat by
    have h := entry.below
    simp only [BitVec.toNat_ofNat] at *
    omega)]
  have low := entry.below
  have align := entry.alignment
  simp only [BitVec.toNat_ofNat] at *
  omega

theorem ipv4_enters_entry_set {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 62) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3068#64) ∧
      t.regs.get? .x12 = some 2 ∧ t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧
      t.regs.get? .x14 = some 4 ∧ t.regs.get? .x2 = some (localStack s).base ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,present,r9,r18,r22,r10,r11,r12,r13,r14,memory⟩ := ipv4_arguments entry family4
  obtain ⟨call,frame,pc,link,_⟩ := enter_entry_set entry c.frame 26 c.pc (-606) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨_,_,start.append call,frame,?_,pc,link,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  · simpa [enterEntrySet,read_put_other] using r9
  · simpa [enterEntrySet,read_put_other] using r18
  · simpa [enterEntrySet,read_put_other] using r22
  · simpa [enterEntrySet,read_put_other] using r10
  · simpa [enterEntrySet,read_put_other] using r11
  · simpa [enterEntrySet,read_put_other] using r12
  · simpa [enterEntrySet,read_put_other] using r13
  · simpa [enterEntrySet,read_put_other] using r14
  · simpa [enterEntrySet,read_put_other] using c.stack
  · simpa [enterEntrySet] using memory

theorem before_first_call_byte {p : Placement} {s t : Machine} {base a : Address}
    (entry : Entry p s base) (memory : t.mem = (spillMemory p s 13).mem)
    (readable : Readable s base a) (outside : ¬(stack s).Contains a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  have preserved := push_preserves_readable entry readable outside 13 (by decide)
  change (t.mem[(p.physical a).toNat]?).getD 0 = _
  rw [memory, ← push_mem p s base 13]
  exact preserved

theorem before_first_call_table {p : Placement} {s t : Machine} {base a : Address}
    (entry : Entry p s base) (memory : t.mem = (spillMemory p s 13).mem)
    (inside : (table s).Contains a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply before_first_call_byte entry memory
  · exact ⟨table s,by simp [readRegions],inside⟩
  · intro stackOwned
    exact entry.stackApart (table s) (by simp) a stackOwned inside

end Discv5.SetEndpoint.RISCV64
