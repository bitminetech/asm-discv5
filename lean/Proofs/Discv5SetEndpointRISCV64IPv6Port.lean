import Proofs.Discv5SetEndpointRISCV64IPv6Boundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem ipv6_port_setup {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 45 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,pretrace,child,path,firstFrame,firstLoans,firstMemory,firstState,ready,done,result,c,present,r9,r18,r22,bound⟩ := ipv6_after_first_call entry family6
  have childAbi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) v child ready done
  have firstSp := childAbi.2.1.symm.trans c.stack
  have spill := child_spill_preserved entry firstSp firstState ready done (spill_initial firstMemory)
  have r10 : v.regs.get? .x10 = some (firstCode p u) := result.1
  obtain ⟨a,c42⟩ := c.orAt (j := (42 : SiteIndex)) entry .x22 .x22 .x10 0 (firstCode p u)
    (by simpa [prepared,Gpr.read,read_put_other] using r22)
    (by simpa [prepared,Gpr.read,read_put_other] using r10) rfl rfl
  obtain ⟨b,c43⟩ := c42.auipcAt (j := (43 : SiteIndex)) entry .x19 (-1) rfl rfl
  obtain ⟨d,c44⟩ := c43.addAt (j := (44 : SiteIndex)) entry .x19 .x19
    (sitePC base 42 + ((-1#20) ++ 0#12).signExtend 64) 926
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨e,c45⟩ := c44.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 4 rfl rfl rfl
  refine ⟨u,v,_,_,(((path.append a).append b).append d).append e,c45,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · rfl
  · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22]
  change base + 114#64 + (-4096#64) + 926#64 = base - 3056#64
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
  rfl


theorem ipv6_load_port {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 46 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_setup entry family6
  have reads : ∀ k < 8, Readable s base (endpointAddress s + (0#12).signExtend 64 + BitVec.ofNat 64 k) := by
    intro k hk
    apply endpoint_readable
    simpa using endpoint_span entry 0 8 (by decide) k hk
  have aligned : (endpointAddress s + (0#12).signExtend 64).toNat % 8 = 0 := by
    simpa using entry.endpointAligned
  obtain ⟨load,cl⟩ := c.loadAt (j := (46 : SiteIndex)) entry .x18 .x5 (endpointAddress s) 0
    (by simpa [prepared,Gpr.read,read_put_other] using r18) reads aligned rfl rfl
  have same := endpoint_word_preserved entry c.frame 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at same
  refine ⟨u,v,_,_,path.append load,cl,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact present.writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,port, same,memory,r9,r18,r22,r19,r20]


theorem ipv6_port_dispatch {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧
      (if port p s = 0#64 then Cursor p s base 62 t else Cursor p s base 47 t) ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_load_port entry family6
  by_cases zero : port p s = 0#64
  · obtain ⟨branch,next⟩ := c.equalAt (j := (62 : SiteIndex)) entry .x5 .zero (port p s) 0 true 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,next⟩ := c.equalAt (j := (47 : SiteIndex)) entry .x5 .zero (port p s) 0 false 44
      (by simpa [prepared,Gpr.read,read_put_other] using r5) rfl rfl (by simp [zero]) rfl
    refine ⟨u,v,_,_,path.append branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · simpa [zero] using next
    · exact memory
    · exact present.jumpTo _
    all_goals simp [jumpTo,read_put_other,memory,r9,r18,r22,r19,r20,r5]


theorem ipv6_port_width {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 51 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x5 = some (port p s) ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_dispatch entry family6
  have c47 : Cursor p s base 47 t := by simpa [nonzero] using c
  obtain ⟨a,c48⟩ := c47.addAt (j := (48 : SiteIndex)) entry .x21 .zero 0 2 rfl rfl rfl
  obtain ⟨b,c49⟩ := c48.addAt (j := (49 : SiteIndex)) entry .x17 .zero 0 256 rfl rfl rfl
  by_cases small : (port p s).toNat < 256
  · obtain ⟨branch,c50⟩ := c49.orderAt (j := (50 : SiteIndex)) entry .x5 .x17 (port p s) 256 false false 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    obtain ⟨last,c51⟩ := c50.addAt (j := (51 : SiteIndex)) entry .x21 .zero 0 1 rfl rfl rfl
    refine ⟨u,v,_,_,(((path.append a).append b).append branch).append last,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · exact memory
    · exact (((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _).writeAdvance _ _ _ _ _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]
  · obtain ⟨branch,c51⟩ := c49.orderAt (j := (51 : SiteIndex)) entry .x5 .x17 (port p s) 256 false true 6
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [small] <;> omega) rfl
    refine ⟨u,v,_,_,((path.append a).append b).append branch,c51,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
    · exact memory
    · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).jumpTo _
    all_goals simp [portWidth,small,jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5]


theorem ipv6_store_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Cursor p s base 54 t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r5,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_port_width entry family6 nonzero
  obtain ⟨a,c52⟩ := c.stackAddressAt (j := (52 : SiteIndex)) entry .x10 112 rfl rfl
  obtain ⟨b,c53⟩ := c52.moveAt (j := (53 : SiteIndex)) entry .x11 .x5 (port p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5) rfl rfl
  obtain ⟨d,c54⟩ := c53.moveAt (j := (54 : SiteIndex)) entry .x12 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,_,_,((path.append a).append b).append d,c54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact ((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,memory,r9,r18,r22,r19,r20,r5,r21]


theorem ipv6_enters_store {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧ t.mem = v.mem ∧ SavedPresent t ∧
      t.regs.get? .PC = some (storeBEPC base) ∧ t.regs.get? .x1 = some (resumePC base 150) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x19 = some (base - 3056#64) ∧ t.regs.get? .x20 = some 4 ∧
      t.regs.get? .x21 = some (portWidth p s) ∧ t.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x11 = some (port p s) ∧ t.regs.get? .x12 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧ SpillIntact p s v := by
  obtain ⟨u,v,t,trace,path,c,memory,present,r9,r18,r22,r19,r20,r21,r10,r11,r12,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ := ipv6_store_arguments entry family6 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_store_be entry c.frame 54 c.pc (-4966) rfl rfl rfl (store_be_halfword entry)
  refine ⟨u,v,_,_,path.append call,frame,?_,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩
  · exact memory
  · exact present.enterStoreBE _ _
  all_goals simp [enterStoreBE,read_put_other,memory,c.stack,r9,r18,r22,r19,r20,r21,r10,r11,r12]

theorem ipv6_after_store {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v storeInput t trace, Replay p base (Discv5.LogDistance.RISCV64.link s) s trace t ∧ Cursor p s base 55 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3056#64) ∧
      t.regs.get? .x20 = some 4 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,pretrace,path,frame,memory,present,pc,ret,sp,r9,r18,r22,r19,r20,r21,pointer,value,length,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ :=
    ipv6_enters_store entry family6 nonzero
  obtain ⟨t,child,childPath,call,next,kept,returned,stackEq,count,tableSame,bytes⟩ :=
    ipv4_store_call entry frame pc ret sp pointer value length
  have pc' : t.regs.get? .PC = some (sitePC base 55) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  refine ⟨u,v,w,t,_,path.append childPath,⟨next,pc',stack'⟩,store_saved_present present kept,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,bytes,?_⟩
  · exact (kept.protectedRegisters .x9 rfl).trans r9
  · exact (kept.protectedRegisters .x18 rfl).trans r18
  · exact (kept.protectedRegisters .x22 rfl).trans r22
  · exact (kept.protectedRegisters .x19 rfl).trans r19
  · exact (kept.protectedRegisters .x20 rfl).trans r20
  · exact (kept.protectedRegisters .x21 rfl).trans r21
  · intro a hit
    rw [tableSame a hit]
    change (w.mem[(p.physical a).toNat]?).getD 0 = (v.mem[(p.physical a).toNat]?).getD 0
    rw [memory]
  · have storeReady := ipv4_store_entry entry frame pc ret sp pointer value length
    exact store_spill_preserved entry pointer length storeReady call (spill_intact_memory spill memory)

theorem ipv6_second_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ Cursor p s base 60 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3056#64) ∧
      t.regs.get? .x12 = some 4 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,c,present,r9,r18,r22,r19,r20,r21,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv6_after_store entry family6 nonzero
  obtain ⟨a,c56⟩ := c.moveAt (j := (56 : SiteIndex)) entry .x10 .x9 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using r9) rfl rfl
  obtain ⟨b,c57⟩ := c56.moveAt (j := (57 : SiteIndex)) entry .x11 .x19 (base - 3056#64)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r19) rfl rfl
  obtain ⟨d,c58⟩ := c57.moveAt (j := (58 : SiteIndex)) entry .x12 .x20 4
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r20) rfl rfl
  obtain ⟨e,c59⟩ := c58.stackAddressAt (j := (59 : SiteIndex)) entry .x13 112 rfl rfl
  obtain ⟨f,c60⟩ := c59.moveAt (j := (60 : SiteIndex)) entry .x14 .x21 (portWidth p s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r21) rfl rfl
  refine ⟨u,v,w,_,_,((((path.append a).append b).append d).append e).append f,c60,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · exact ((((present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,r9,r18,r22,r19,r20,r21]
  · intro address hit
    exact same address hit
  · exact bytes
  · exact spill

theorem ipv6_enters_second {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v w t trace, Replay p base (link s) s trace t ∧ Frame p s t ∧ SavedPresent t ∧
      t.regs.get? .PC = some (entrySetPC base) ∧ t.regs.get? .x1 = some (resumePC base 164) ∧
      t.regs.get? .x2 = some (localStack s).base ∧ t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some (firstCode p u) ∧
      t.regs.get? .x10 = some (stateAddress s) ∧ t.regs.get? .x11 = some (base - 3056#64) ∧
      t.regs.get? .x12 = some 4 ∧ t.regs.get? .x13 = some ((localStack s).base + 112#64) ∧
      t.regs.get? .x14 = some (portWidth p s) ∧ Frame p s u ∧ FirstLoans s base u true ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧
      Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      w.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      w.regs.get? .x11 = some (port p s) ∧ w.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output w).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer w + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue w)
            (Discv5.StoreBE.RISCV64.output w).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,z,trace,path,c,present,r9,r18,r22,r10,r11,r12,r13,r14,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,same,bytes,spill⟩ :=
    ipv6_second_arguments entry family6 nonzero
  obtain ⟨call,frame,pc,ret,_⟩ := enter_entry_set entry c.frame 60 c.pc (-708) rfl rfl rfl (entry_set_halfword entry)
  refine ⟨u,v,w,_,_,path.append call,frame,?_,pc,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,?_,?_⟩
  · exact ((present.put .nextPC _).put .x1 _).put .PC _
  all_goals try simp [enterEntrySet,read_put_other,c.stack,r9,r18,r22,r10,r11,r12,r13,r14]
  · exact same
  · exact bytes
  · exact spill

end Discv5.SetEndpoint.RISCV64
