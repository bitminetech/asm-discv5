import Proofs.Discv5SetEndpointRISCV64SecondBoundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem ipv6_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ Cursor p s base 40 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3060#64) ∧ t.regs.get? .x12 = some 3 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 16 ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch entry
  have not4 : family p s ≠ 4#64 := by rw [family6]; decide
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c34⟩ := c33.notEqualAt (j := (34 : SiteIndex)) entry .x5 .x17 (family p s) 6 false 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [family6]) rfl
  obtain ⟨a,c35⟩ := c34.moveAt (j := (35 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r9) rfl rfl
  obtain ⟨b,c36⟩ := c35.auipcAt (j := (36 : SiteIndex)) entry .x11 (-1) rfl rfl
  obtain ⟨d,c37⟩ := c36.addAt (j := (37 : SiteIndex)) entry .x11 .x11
    (sitePC base 35 + ((-1#20) ++ 0#12).signExtend 64) 946
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c38⟩ := c37.addAt (j := (38 : SiteIndex)) entry .x12 .zero 0 3 rfl rfl rfl
  obtain ⟨f,c39⟩ := c38.addAt (j := (39 : SiteIndex)) entry .x13 .x18 (endpointAddress s) 16
    (by simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18) rfl rfl
  obtain ⟨g,c40⟩ := c39.addAt (j := (40 : SiteIndex)) entry .x14 .zero 0 16 rfl rfl rfl
  refine ⟨_,_,(((((((start.append init).append branch).append a).append b).append d).append e).append f).append g,c40,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((((((((present.writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _)
  all_goals try simp [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,memory]
  · change base + 90#64 + (-4096#64) + 946#64 = base - 3060#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact memory

theorem ipv6_enters_entry_set {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ trace t, Replay p base (link s) s trace t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 106) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x10 = some (stateAddress s) ∧
      t.regs.get? .x11 = some (base - 3060#64) ∧ t.regs.get? .x12 = some 3 ∧
      t.regs.get? .x13 = some (endpointAddress s + 16#64) ∧ t.regs.get? .x14 = some 16 ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,present,r9,r18,r22,r10,r11,r12,r13,r14,memory⟩ := ipv6_arguments entry family6
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 40 c.pc (-650) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨_,_,start.append call,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,r9,r18,r22,r10,r11,r12,r13,r14,c.stack]
  exact memory

end Discv5.SetEndpoint.RISCV64
